module

public import K4D10S.PathCert

/-! K4D10S.PathOK — concrete goal predicates for PathCert (native, Neon review pending).
`okPath L p q w`: w has L distinct vertices < 5, starts at p, ends at q.
`okHam S T w`: w is a Hamilton path of {0,…,4} (5 distinct vertices < 5) starting in S and ending in T. -/

@[expose] public section
namespace K4D10S.PC

def nodupN : List Nat → Bool
  | [] => true
  | x :: t => !t.contains x && nodupN t

def okPath (L p q : Nat) (w : List Nat) : Bool :=
  w.length == L && nodupN w && w.all (· < 5) && w.head? == some p && w.getLast? == some q

def okHam (S T : List Nat) (w : List Nat) : Bool :=
  w.length == 5 && nodupN w && w.all (· < 5) && (w.head?.map S.contains == some true) &&
    (w.getLast?.map T.contains == some true)

end K4D10S.PC
end
