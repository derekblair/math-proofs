import Std
namespace Chrome
def graph : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3),(2,4)]
def heads (o : Nat) : List (Nat × Nat × Nat) :=
  (List.range 8).map fun i =>
    let (u,v) := graph[i]?.getD (0,0)
    (u,v,if o.testBit i then v else u)
def indegreeParity (o : Nat) : Nat :=
  (heads o).foldl (fun a (_,_,v) => Nat.xor a (1 <<< v)) 0
def heavy (o X : Nat) : Bool :=
  (List.range 5).any fun v =>
    let indeg := (heads o).countP fun (a,b,d) =>
      d == v && X.testBit a != X.testBit b
    (if v < 2 then 1 else 2) < indeg
def good (o : Nat) : Bool :=
  ((List.range 32).filter fun X => X.testBit 0 && !(X.testBit 1)).all (heavy o)
def even (p : Nat) : Bool :=
  ((List.range 5).countP (p.testBit ·))%2 == 0

def cert : List Nat := [0,1,2,137,200,201,64,65,8,9,128,129,192,193,72,73]

theorem all_orientations_heavy : cert.all good = true := by decide
theorem all_parity_classes : cert.map indegreeParity = (List.range 32).filter even := by decide
#print axioms all_orientations_heavy
#print axioms all_parity_classes
end Chrome
