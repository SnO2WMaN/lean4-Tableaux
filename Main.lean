import Tableaux

def main : IO Unit :=
  IO.println ([♯0, ♯0 ➝ ♯1] ⊢ₜ ♯1)

#eval main
