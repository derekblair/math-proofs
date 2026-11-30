import Std
namespace PureInternalMatching

abbrev Wire := Nat × Nat × Nat × Nat × Nat
def edges : List Wire :=
 [(0,0,1,0,0), (0,1,2,0,1), (1,1,3,0,1), (2,1,4,0,0),
  (3,1,5,0,0), (4,1,6,0,1), (5,1,7,0,1)]
def pendant : List (Nat × Nat) :=
 [(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(6,1),(6,2),(7,1),(7,2)]
def hues : List (List Nat) :=
 [[1,2,3],[1,2,3],[1,2,3],[1,3,2],[2,1,3],[3,1,2],[2,1,3],[2,1,3]]
def K5 : List (Nat × Nat) :=
 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def port (u p : Nat) : Nat := hues[u]![p]!
def switch (a b h : Nat) : Nat :=
  ((h <<< (2*a)) ^^^ (h <<< (2*b))) % 256
def insertBasis (B : List Nat) (x : Nat) : List Nat :=
  let r := B.foldl (fun z p => if z.testBit p.log2 then z ^^^ p else z) x
  if r == 0 then B else B ++ [r]

def fixture : Bool :=
  hues.all (fun q => q.length == 3 && q.contains 1 && q.contains 2 && q.contains 3) &&
  edges.all (fun (u,p,v,q,rare) => (port u p != port v q) == (rare == 1)) &&
  edges.foldl (fun r (u,p,v,q,b) =>
    if b == 1 then r ^^^ (port u p ^^^ port v q) else r) 0 == 0 &&
  ((((K5.zip pendant).map (fun ((a,b),(u,p)) => switch a b (port u p))).foldl
      insertBasis []).length == 8)

theorem physical_fixture : fixture = true := by decide
theorem forced_four (k : Nat) (r : 4 ≤ k) (cover : 2*k ≤ 8) : k = 4 := by omega
theorem exact_total :
    (3780+3792+1920+962)*2^13 = 85639168 := by decide
#print axioms physical_fixture
#print axioms forced_four
#print axioms exact_total
end PureInternalMatching
