import Std
set_option maxRecDepth 8000
set_option maxHeartbeats 0
namespace BasalSharp
inductive Tree where
  | leaf : Nat → Tree
  | join : Tree → Tree → Tree
deriving Repr

def lp (i : Nat) : List Nat := [(1 <<< i) % 32]
def fp (X Y : List Nat) : List Nat := ((X.flatMap fun a => Y.flatMap fun b =>
  let p := a%32 ^^^ b%32
  let v := a/32 ^^^ b/32 ^^^ b%32
  [32*p+v,32*p+(p^^^v)])).eraseDups
def profile : Tree → List Nat
  | .leaf i => lp i
  | .join X Y => fp (profile X) (profile Y)

def countMark (m : Nat) : Tree → Nat
  | .leaf i => if i=m then 1 else 0
  | .join a b => countMark m a + countMark m b

def bitset (X : List Nat) : Nat := X.foldl (fun z a => z ||| (1 <<< a)) 0
def cutDefs := [1,2,4,8,16,3,5,9,17,6,10,18,12,20,24]
def hasPure (X : List Nat) : Bool :=
  let z := bitset X
  cutDefs.any fun d => X.all fun a =>
    z.testBit (a^^^d) && z.testBit (a^^^(32*d))

def support : Tree → Nat
  | .leaf m => 1 <<< m
  | .join a b => support a ||| support b

def keepDisjoint (bits S : Nat) : Nat :=
  (List.range 64).foldl (fun w u =>
    if (u&&&S)==0 && bits.testBit u then w ||| (1 <<< u) else w) 0
def clades : Tree → Nat
  | .leaf m => 1 <<< (1 <<< m)
  | .join a b =>
      (1 <<< (support a ||| support b)) |||
      keepDisjoint (clades a) (support b) |||
      keepDisjoint (clades b) (support a)

def T : Tree :=
  .join (.join (.join (.join (.join (.leaf 2) (.leaf 0)) (.leaf 3))
    (.join (.join (.leaf 3) (.leaf 2)) (.leaf 0))) (.leaf 1)) (.leaf 1)
def Q : Tree := .join (.join T (.leaf 4)) (.leaf 4)
def F : Tree := .join Q (.leaf 5)

def dirty (X : List Nat) (i : Nat) : Bool :=
  X.any fun a =>
    let p := a/32
    let v := a%32
    let px := if i<5 then p.testBit i else ((List.range 5).filter p.testBit).length % 2 == 1
    let vx := if i<5 then v.testBit i else ((List.range 5).filter v.testBit).length % 2 == 0
    !px && !vx

theorem sharp_basal :
    (profile T).length = 36 ∧ (profile Q).length = 108 ∧ (profile F).length = 216 ∧
    hasPure (profile T) = false ∧ hasPure (profile Q) = false ∧ hasPure (profile F) = false ∧
    support Q = 31 ∧ support F = 63 ∧ countMark 5 F = 1 ∧
    (List.range 6).filter (dirty (profile F)) = [0,1,2,3,4] := by decide

#print axioms sharp_basal
end BasalSharp
