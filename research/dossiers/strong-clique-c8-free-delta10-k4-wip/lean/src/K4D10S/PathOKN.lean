module

public import K4D10S.PathOK

/-! K4D10S.PathOKN — goal predicate for PathCert on n vertices (native, Neon review pending).
`okPathN n L p q w`: w has L distinct vertices < n, starts at p, ends at q. -/

@[expose] public section
namespace K4D10S.PC

def okPathN (n L p q : Nat) (w : List Nat) : Bool :=
  w.length == L && nodupN w && w.all (· < n) && w.head? == some p && w.getLast? == some q

end K4D10S.PC
end
