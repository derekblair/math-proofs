import Std

namespace TokushigeTwoTail
abbrev Triple := Int × Int × Int
abbrev TwoRows := Triple × Triple
abbrev Block := Int × TwoRows

def Shift (j : Fin 3) (v : Triple) : Triple :=
  if j = 0 then v else if j = 1 then (v.2.1,v.2.2,v.1) else (v.2.2,v.1,v.2.1)

def plus (x y : Triple) (d : Int) : Triple :=
  (x.1+y.1-d,x.2.1+y.2.1-d,x.2.2+y.2.2-d)

def next (s : TwoRows) (b : Block) (j : Fin 3) : TwoRows :=
  (plus s.1 (Shift j b.2.1) b.1, plus s.2 (Shift j b.2.2) b.1)

def band (r : Int) (s : Triple) : Bool :=
  decide (s.1+s.2.1+s.2.2=1 ∧
    -r≤s.1 ∧ s.1≤r+1 ∧ -r≤s.2.1 ∧ s.2.1≤r+1 ∧ -r≤s.2.2 ∧ s.2.2≤r+1)

def good (s : TwoRows) : Bool := band 4 s.1 && band 5 s.2

def histogram (d : Int) (s : Triple) : Prop :=
  s.1+s.2.1+s.2.2=3*d ∧ 0≤s.1 ∧ 0≤s.2.1 ∧ 0≤s.2.2

def valid (b : Block) : Prop :=
  (b.1=1 ∨ b.1=2) ∧ histogram b.1 b.2.1 ∧ histogram b.1 b.2.2

instance (b : Block) : Decidable (valid b) := by
  unfold valid histogram
  infer_instance

def initial : TwoRows := ((1,0,0),(1,0,0))
def first : Block := (1,((0,0,3),(0,0,3)))
def second (j : Fin 3) : Block :=
  (2,((0,0,6),if j=0 then (6,0,0) else if j=1 then (0,6,0) else (0,0,6)))
def third (j j' : Fin 3) : Block :=
  (2,((0,0,6),if j=0 then (if j'=1 then (0,3,3) else (0,0,6))
             else if j=1 then (if j'=0 then (3,0,3) else (0,0,6))
             else if j'=0 then (6,0,0) else (0,6,0)))

theorem legal : valid first ∧ (∀ j, valid (second j)) ∧ (∀ j j', valid (third j j')) := by decide

/-- A three-move adversary refutes the universal two-tail *online*
rotation lift, not offline marking and not Tokushige's problem. -/
theorem three_move_online_barrier :
    good initial = true ∧
    ∀ j j' j'' : Fin 3,
      let s₁ := next initial first j
      let s₂ := next s₁ (second j) j'
      let s₃ := next s₂ (third j j') j''
      (good s₁ && good s₂ && good s₃) = false := by decide

#print axioms legal
#print axioms three_move_online_barrier
end TokushigeTwoTail
