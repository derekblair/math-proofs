import Lean
namespace PP12InvolutionFour
abbrev Edges := List (Nat × Nat)

def step (E : Edges) (S : List Nat) : List Nat :=
 (List.range 8).filter fun u => S.contains u || E.any (fun (x,y) =>
   (x==u && S.contains y) || (y==u && S.contains x))
def reach (E : Edges) (S : List Nat) : Nat → List Nat
 | 0 => S
 | n+1 => reach E (step E S) n
def connected (E : Edges) : Bool := (reach E [0] 8).length == 8
def bipartite (E : Edges) : Bool :=
 (List.range 256).any fun c => E.all (fun (x,y) => c.testBit x != c.testBit y)

def canonicalPacks : List (List Edges) :=
 [[[(0,1),(2,3),(4,5),(6,7)],[(0,2),(1,3),(4,6),(5,7)],[(0,3),(1,2),(4,7),(5,6)]],
  [[(0,1),(2,3),(4,5),(6,7)],[(0,2),(1,3),(4,6),(5,7)],[(0,4),(1,5),(2,6),(3,7)]],
  [[(0,1),(2,3),(4,5),(6,7)],[(0,2),(1,3),(4,6),(5,7)],[(0,4),(1,5),(2,7),(3,6)]],
  [[(0,1),(2,3),(4,6),(5,7)],[(0,2),(1,3),(4,5),(6,7)],[(0,3),(1,2),(4,7),(5,6)]],
  [[(0,1),(2,3),(4,6),(5,7)],[(0,2),(1,3),(4,5),(6,7)],[(0,4),(1,5),(2,6),(3,7)]],
  [[(0,1),(2,3),(4,6),(5,7)],[(0,2),(1,3),(4,5),(6,7)],[(0,4),(1,5),(2,7),(3,6)]]]

def fixedIn (E : Edges) : Nat :=
 (E.filter (fun (x,y) => Nat.xor x 1 == y)).length

-- The small sort is implemented explicitly for kernel reduction.
def natInsert (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y::ys => if x ≤ y then x::y::ys else y::natInsert x ys
def natSort : List Nat → List Nat
 | [] => []
 | x::xs => natInsert x (natSort xs)
def signatures2 :=
 canonicalPacks.map fun P =>
   (natSort (P.map fixedIn), connected P.flatten, bipartite P.flatten)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem literalSignatures : signatures2 =
 [([0,0,4],false,false),([0,0,4],true,true),([0,0,4],true,false),
  ([0,2,2],false,false),([0,2,2],true,true),([0,2,2],true,false)] := by decide

theorem arithmetic :
  24*24*8=4608 ∧ 36+144+144+72+288+288=972 ∧
  10584*16=170496-1152 ∧ 34042*4608=156865536 := by decide

#print axioms PP12InvolutionFour.literalSignatures
#print axioms PP12InvolutionFour.arithmetic
end PP12InvolutionFour
