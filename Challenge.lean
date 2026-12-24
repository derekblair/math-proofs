module
public import Std
@[expose] public section

namespace ParityKS
abbrev Grid := Nat → Nat → Int
abbrev XY := Nat×Nat
def sumTo (f : Nat→Int) : Nat→Int
  | 0 => 0
  | n+1 => sumTo f n+f n
def prefGrid (A : Grid) (x y : Nat) : Int := sumTo (fun i=>sumTo (A i) y) x
def oddCell (P:Nat→Nat→Bool) (i j:Nat) : Bool :=
  (P (i+1) (j+1) != P i (j+1)) != (P (i+1) j != P i j)
def signedCell (P:Nat→Nat→Bool) (A:Grid) : Prop :=
  ∀ i j, if oddCell P i j then A i j = 1 ∨ A i j = -1 else A i j=0
def capOne (S:Grid) : Prop := ∀i j,-1≤S i j ∧ S i j≤1
def allCells (X Y:Nat) : List XY := (List.range X).flatMap fun i=>(List.range Y).map fun j=>(i,j)
def points (P:Nat→Nat→Bool) (X Y:Nat) : List XY := (allCells X Y).filter fun p=>oddCell P p.1 p.2
def outerZero (P:Nat→Nat→Bool) (X Y:Nat) : Prop :=
  ∀i j, i=0 ∨ j=0 ∨ X≤i ∨ Y≤j → P i j=false
def maskGrid (ps:List XY) (b:List Bool) : Grid := fun i j=>
  if (i,j)∈ps then
    if (b[ps.idxOf (i,j)]?).getD false then 1 else -1
  else 0
def allStates : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((allStates n).map (List.cons false)) ++ ((allStates n).map (List.cons true))
def fixedLabels (n k : Nat) : List (List Bool) :=
  (allStates n).filter (fun bs => bs.count true == k)
def pascalChoose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => pascalChoose n 0
  | n+1,k+1 => pascalChoose n (k+1) + pascalChoose n k
noncomputable def goodMasks (P:Nat→Nat→Bool) (X Y:Nat) : List (List Bool) := by
  classical
  exact (allStates (points P X Y).length).filter fun b=>decide (capOne (prefGrid (maskGrid (points P X Y) b)))
end ParityKS

namespace StrictGuard2
structure Event where
  x:Int
  y:Int
  w:Int
  deriving DecidableEq, Repr
def fs (l:List Event) (p:Event→Bool):Int:=((l.filter p).map Event.w).sum
def side (x a:Int) (b:Bool):Bool:=if b then decide (x<a) else decide (a<x)
def quad (l:List Event) (a b:Int) (L B:Bool):Int:=fs l (fun e=>side e.x a L&&side e.y b B)
def sides:List Bool:=[false,true]
def absScore (l:List Event) (e:Event):Nat:=
  ((sides.flatMap (fun L=>sides.map (fun B=>(quad l e.x e.y L B).natAbs))).max?).getD 0
def groupMax (l:List Event) (c:Int):Nat:=
  (((l.filter (fun e=>decide (e.w=c))).map (absScore l)).max?).getD 0
def groupScore (l:List Event):Nat:=groupMax l 1+groupMax l (-1)
def probeN (W H:Nat):Nat:=(W+1)*(H+1)
end StrictGuard2
namespace GP2
open StrictGuard2
def axes (a b:Event):Prop:=a.x≠b.x∧a.y≠b.y
def distinct (l:List Event):Prop:=l.Pairwise axes
end GP2
namespace StrictPopulation
def bits (l:List StrictGuard2.Event):List Bool:=l.map (fun e=>decide (e.w=1))
end StrictPopulation
namespace GP2Pop
open ParityKS StrictGuard2
def nFill (P:Nat→Nat→Bool) (X Y:Nat):Nat:=((points P X Y).length+12*probeN X Y+6)/2
def xy (e:Event):Int×Int:=(e.x,e.y)
end GP2Pop

namespace GP2Registry
open ParityKS StrictGuard2 GP2 StrictPopulation GP2Pop
/-- A finite signed-grid to strict two-dimensional FF permutation-count identity.
The observation has unnormalized score 3. All balanced indexed labelings of
one distinct-axis cloud are represented once. The external planar counting-CSP
and grid drawing preprocessing are NOT asserted by this theorem. -/
theorem grid_exact_ff_population (P:Nat→Nat→Bool) (X Y:Nat)
    (hb:outerZero P X Y) (A:Grid) (hs:signedCell P A) (hc:capOne (prefGrid A)):
    ∃ (n:Nat) (obs:List Event) (pop:List (List Event)),
      n=2*(points P X Y).length+24*probeN X Y+10 ∧
      obs∈pop ∧ groupScore obs=3 ∧
      pop.length=pascalChoose n (n/2) ∧
      (pop.filter fun l=>decide (3≤groupScore l)).length+
        (goodMasks P X Y).length*8^(probeN X Y)*2*2^(nFill P X Y)=pop.length ∧
      (∀ l∈pop, (bits l).length=n∧(bits l).count true=n/2∧
        l.map xy=obs.map xy∧distinct l ∧ (∀ e∈l,e.w=1∨e.w= -1)) ∧
      (∀ l∈pop,∀ t∈pop,bits l=bits t→l=t) ∧
      pop.Nodup ∧
      (∀ b∈fixedLabels n (n/2),∃ l∈pop,bits l=b) := by sorry
end GP2Registry
end
