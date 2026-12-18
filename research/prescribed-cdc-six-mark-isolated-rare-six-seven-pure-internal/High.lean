import Std
namespace PureHigh
abbrev Wire := Nat × Nat × Nat × Nat × Nat
def switch (a b h : Nat) : Nat :=
  ((h <<< (2*a)) ^^^ (h <<< (2*b))) % 256
def insertBasis (B : List Nat) (x : Nat) : List Nat :=
  let r := B.foldl (fun z p => if z.testBit p.log2 then z ^^^ p else z) x
  if r == 0 then B else B ++ [r]

def passes (edges : List Wire) (tags : List (Nat × Nat))
    (hues : List (List Nat)) (k5 : List (Nat × Nat)) : Bool :=
  let port := fun u p => hues[u]![p]!
  hues.all (fun q => q.length == 3 && q.contains 1 && q.contains 2 && q.contains 3) &&
  edges.all (fun (u,p,v,q,rare) => (port u p != port v q) == (rare == 1)) &&
  edges.foldl (fun r (u,p,v,q,b) =>
    if b == 1 then r ^^^ (port u p ^^^ port v q) else r) 0 == 0 &&
  ((((k5.zip tags).map (fun ((a,b),(u,p)) => switch a b (port u p))).foldl
      insertBasis []).length == 8)

def example6 : Bool :=
  passes [(0, 0, 1, 0, 1), (0, 1, 2, 0, 1), (0, 2, 3, 0, 1), (1, 1, 4, 0, 0), (1, 2, 5, 0, 1), (2, 1, 6, 0, 1), (4, 1, 7, 0, 1)] [(2, 2), (3, 1), (3, 2), (4, 2), (5, 1), (5, 2), (6, 1), (6, 2), (7, 1), (7, 2)] [[1, 2, 3], [2, 1, 3], [1, 2, 3], [1, 2, 3], [1, 2, 3], [1, 2, 3], [1, 2, 3], [1, 3, 2]] [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
theorem physical_6 : example6 = true := by decide
#print axioms physical_6

def example7 : Bool :=
  passes [(0, 0, 1, 0, 1), (0, 1, 2, 0, 1), (0, 2, 3, 0, 1), (1, 1, 4, 0, 1), (1, 2, 5, 0, 1), (2, 1, 6, 0, 1), (4, 1, 7, 0, 1)] [(2, 2), (3, 1), (3, 2), (4, 2), (5, 1), (5, 2), (6, 1), (6, 2), (7, 1), (7, 2)] [[1, 2, 3], [2, 1, 3], [1, 2, 3], [1, 2, 3], [2, 1, 3], [1, 2, 3], [3, 1, 2], [3, 1, 2]] [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
theorem physical_7 : example7 = true := by decide
#print axioms physical_7


theorem case_arithmetic : 87715840+10704896 = 98420736 := by decide
#print axioms case_arithmetic
end PureHigh
