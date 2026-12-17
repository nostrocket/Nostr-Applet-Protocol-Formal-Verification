#!/usr/bin/env python3
"""A failed WebRTC lock must post no hello and must not run the following script.

Runs the bootstrap from PrintBootstrap.lean in a sandboxed srcdoc under Chrome.
The guest marker is an inline script after the bootstrap, in the napplet-script
position. A control posts one hello and sets the marker. A non-configurable
constructor installed before the bootstrap must do neither.
"""

import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

CASES = [
    ("control", None, "allow-scripts allow-same-origin", True),
    ("rtc", "RTCPeerConnection", "allow-scripts allow-same-origin", False),
    ("webkit", "webkitRTCSessionDescription", "allow-scripts allow-same-origin", False),
    ("prefix", "RTCSynthetic", "allow-scripts allow-same-origin", False),
    ("opaque", "RTCPeerConnection", "allow-scripts", False),
]


def chrome_bin():
    env = os.environ.get("CHROME")
    if env:
        return env
    for name in ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser"):
        found = shutil.which(name)
        if found:
            return found
    return None


def bootstrap_js():
    proc = subprocess.run(
        ["lake", "env", "lean", "--run", "PrintBootstrap.lean"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    js = proc.stdout
    if not js.startswith("(function"):
        raise SystemExit("bootstrap did not start with the expected function")
    if "<" in js:
        raise SystemExit("bootstrap contains '<'")
    return js


def page(js):
    cases = [
        {"name": name, "lock": lock, "sandbox": sandbox}
        for name, lock, sandbox, _expect in CASES
    ]
    return """<!doctype html>
<html><head>
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'">
</head><body>
<pre id="out">pending</pre>
<script>
var boot = """ + json.dumps(js) + """;
var cases = """ + json.dumps(cases) + """;
var log = {};
cases.forEach(function (c) { log[c.name] = {hellos: 0, markers: 0, guest: null}; });
window.addEventListener("message", function (ev) {
  cases.forEach(function (c) {
    var frame = document.getElementById(c.name);
    if (!frame || ev.source !== frame.contentWindow) return;
    if (ev.data && ev.data.type === "napplet.hello") log[c.name].hellos += 1;
    if (ev.data && ev.data.t === "marker") log[c.name].markers += 1;
  });
});
cases.forEach(function (c) {
  var pre = "";
  if (c.lock) {
    pre = "<script>Object.defineProperty(window," + JSON.stringify(c.lock) +
      ",{value:function(){},writable:false,configurable:false});<\\/script>";
  }
  var marker = "<script>document.documentElement.setAttribute(\\"data-guest\\",\\"1\\");" +
    "parent.postMessage({t:\\"marker\\",k:" + JSON.stringify(c.name) + "},\\"*\\");<\\/script>";
  var src = "<!doctype html><html><head>" +
    "<meta http-equiv=\\"Content-Security-Policy\\" content=\\"default-src 'none'; script-src 'unsafe-inline'\\">" +
    pre + "<script>" + boot + "<\\/script>" + marker + "</head><body></body></html>";
  var frame = document.createElement("iframe");
  frame.id = c.name;
  frame.setAttribute("sandbox", c.sandbox);
  frame.srcdoc = src;
  document.body.appendChild(frame);
});
setTimeout(function () {
  cases.forEach(function (c) {
    var frame = document.getElementById(c.name);
    try {
      log[c.name].guest = frame.contentDocument.documentElement.getAttribute("data-guest");
    } catch (e) {
      log[c.name].guest = "opaque";
    }
  });
  document.getElementById("out").textContent = JSON.stringify(log);
}, 100);
</script>
</body></html>
"""


def main():
    binary = chrome_bin()
    if not binary:
        raise SystemExit("Chrome or Chromium is required for the bootstrap lock check")
    js = bootstrap_js()
    with tempfile.TemporaryDirectory() as tmp:
        html = Path(tmp) / "lock.html"
        html.write_text(page(js), encoding="utf-8")
        profile = Path(tmp) / "profile"
        proc = subprocess.run(
            [
                binary,
                "--headless=new",
                "--disable-gpu",
                "--no-sandbox",
                "--disable-dev-shm-usage",
                f"--user-data-dir={profile}",
                "--virtual-time-budget=3000",
                "--dump-dom",
                str(html),
            ],
            check=False,
            capture_output=True,
            text=True,
            timeout=60,
        )
        text = proc.stdout
        start = text.find("<pre id=\"out\">")
        end = text.find("</pre>")
        if start < 0 or end < 0:
            raise SystemExit("Chrome did not dump the result element")
        raw = text[start + len("<pre id=\"out\">") : end].strip()
        if raw == "pending":
            raise SystemExit("the result script did not run")
        got = json.loads(raw)
    failed = False
    for name, _lock, sandbox, expect_guest in CASES:
        row = got[name]
        if expect_guest:
            ok = row["hellos"] == 1 and row["markers"] == 1 and row["guest"] == "1"
        elif "allow-same-origin" in sandbox:
            ok = row["hellos"] == 0 and row["markers"] == 0 and row["guest"] in (None, "null")
        else:
            ok = row["hellos"] == 0 and row["markers"] == 0 and row["guest"] == "opaque"
        print(f"{name}: {row} {'ok' if ok else 'FAIL'}")
        failed = failed or not ok
    if failed:
        raise SystemExit(1)
    print("bootstrap lock check passed")


if __name__ == "__main__":
    main()
