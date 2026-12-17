import Napplet.Bootstrap

def main : IO Unit :=
  IO.print (Napplet.Bootstrap.bootstrapJs [])
