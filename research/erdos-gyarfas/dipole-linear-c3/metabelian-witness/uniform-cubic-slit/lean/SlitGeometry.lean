prelude
import ReachableSquare
import Init.Core
import Init.Tactics
import Init.Data.List.Basic

namespace OrderTwoSlit

open OrderTwoRecover
universe u v

/-- Sites: left/right shore first, then row. -/
abbrev Node (F : Type u) := Bool × (Bool × F)
abbrev L (r : Bool) {F : Type u} (x : F) : Node F := (false,r,x)
abbrev R (r : Bool) {F : Type u} (x : F) : Node F := (true,r,x)

/-- One retained bridge between L0 and R1. -/
inductive Edge {F : Type u} (A B : Rev F) : Node F → Node F → Prop
  | idEdge (r x) : Edge A B (L r x) (R r x)
  | marked0 (x) : Edge A B (L false x) (R false (A.run x))
  | marked1 (x) : Edge A B (L true x) (R true (B.run x))
  | cross0 (x) : Edge A B (L false x) (R true x)
  | inv {p q} : Edge A B p q → Edge A B q p

/-- Nonempty walk, with the endpoints separate from the list. -/
inductive Walk {F : Type u} (E : Node F → Node F → Prop) :
    Node F → List (Node F) → Node F → Prop
  | edge {p q} : E p q → Walk E p [] q
  | step {p q r mid} : E p q → Walk E q mid r → Walk E p (q :: mid) r

def DistinctFrom {X : Type u} (x : X) : List X → Prop
  | [] => True
  | y :: ys => And (x ≠ y) (DistinctFrom x ys)

def Distinct {X : Type u} : List X → Prop
  | [] => True
  | x :: xs => And (DistinctFrom x xs) (Distinct xs)

def CycleIn {F : Type u} (E : Node F → Node F → Prop) (n : Nat) : Prop :=
  Exists (fun p => Exists (fun mid : List (Node F) =>
    (p :: mid).length = n ∧ Distinct (p :: mid) ∧ Walk E p mid p))

abbrev HasCycle {F : Type u} (A B : Rev F) (n : Nat) : Prop := CycleIn (Edge A B) n

private theorem distinctFrom_map {X : Type u} {Y : Type v} {f : X → Y}
    (hi : ∀ {x y}, f x=f y → x=y) {p : X} {l : List X}
    (h : DistinctFrom p l) : DistinctFrom (f p) (l.map f) := by
  induction l with
  | nil => exact True.intro
  | cons y ys ih => exact ⟨(fun e => h.1 (hi e)),ih h.2⟩

private theorem distinct_map {X : Type u} {Y : Type v} {f : X → Y}
    (hi : ∀ {x y}, f x=f y → x=y) {l : List X}
    (h : Distinct l) : Distinct (l.map f) := by
  induction l with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨distinctFrom_map hi h.1,ih h.2⟩

private theorem length_map_aux {X : Type u} {Y : Type v} (f : X → Y) (l : List X) :
    (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem walk_map {F : Type u} {G : Type v}
    {E : Node F → Node F → Prop} {E' : Node G → Node G → Prop}
    (f : Node F → Node G) (adj : ∀ {x y}, E x y → E' (f x) (f y))
    {p q : Node F} {l : List (Node F)} (h : Walk E p l q) :
    Walk E' (f p) (l.map f) (f q) := by
  induction h with
  | edge e => exact .edge (adj e)
  | step e _ ih => exact .step (adj e) ih

theorem cycle_map {F : Type u} {G : Type v}
    {E : Node F → Node F → Prop} {E' : Node G → Node G → Prop}
    (f : Node F → Node G) (hi : ∀ {x y}, f x=f y → x=y)
    (adj : ∀ {x y}, E x y → E' (f x) (f y)) {n : Nat} (h : CycleIn E n) :
    CycleIn E' n :=
  Exists.elim h (fun p h => Exists.elim h (fun l h =>
    ⟨f p,l.map f,(length_map_aux f (p::l)).trans h.1,
      distinct_map hi h.2.1,walk_map f adj h.2.2⟩))

theorem period_two_c4 {F : Type u} (A B : Rev F) (x : F)
    (h1 : A.run x ≠ x) (h2 : A.run (A.run x) = x) : HasCycle A B 4 := by
  let y := A.run x
  have e : Edge A B (L false y) (R false x) := by
    rw [← h2]
    exact Edge.marked0 y
  refine ⟨L false x, [R false y,L false y,R false x], rfl, ?_, ?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,y,h1,Ne.symm h1]
  case refine_2 => exact .step (.marked0 x) (.step (.inv (.idEdge false y)) (.step e (.edge (.inv (.idEdge false x)))))

theorem plus_two_c8 {F : Type u} (A B : Rev F) (x : F)
    (h1 : ∀ x, A.run x ≠ x) (h2 : A.run (A.run x) ≠ x)
    (hb : B.run x = A.run (A.run x)) : HasCycle A B 8 := by
  let y := A.run x
  let z := A.run y
  have e : Edge A B (R true z) (L true x) := by
    change Edge A B (R true (A.run (A.run x))) (L true x)
    rw [← hb]
    exact .inv (.marked1 x)
  refine ⟨L false x, [R false y,L false y,R false z,L false z,R true z,L true x,R true x], rfl, ?_, ?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,y,z,h1,h2,Ne.symm (h1 x),Ne.symm (h1 (A.run x)),Ne.symm h2]
  case refine_2 =>
    exact .step (.marked0 x) (.step (.inv (.idEdge false y)) (.step (.marked0 y)
      (.step (.inv (.idEdge false z)) (.step (.cross0 z) (.step e
      (.step (.idEdge true x) (.edge (.inv (.cross0 x)))))))))

theorem minus_two_c8 {F : Type u} (A B : Rev F) (x : F)
    (h1 : ∀ x, A.run x ≠ x) (h2 : ∀ x, A.run (A.run x) ≠ x)
    (hb : A.run (A.run (B.run x)) = x) : HasCycle A B 8 := by
  let t := B.run x
  let y := A.run t
  let z := A.run y
  have e : Edge A B (L true z) (R true t) := by
    change Edge A B (L true (A.run (A.run (B.run x)))) (R true (B.run x))
    rw [hb]
    exact .marked1 x
  refine ⟨L false t, [R false y,L false y,R false z,L false z,R true z,L true z,R true t], rfl, ?_, ?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,t,y,z,h1,h2,Ne.symm (h1 (B.run x)),
      Ne.symm (h1 (A.run (B.run x))),Ne.symm (h2 (B.run x))]
  case refine_2 =>
    exact .step (.marked0 t) (.step (.inv (.idEdge false y)) (.step (.marked0 y)
      (.step (.inv (.idEdge false z)) (.step (.cross0 z) (.step (.inv (.idEdge true z))
      (.step e (.edge (.inv (.cross0 t)))))))))

/-- Literal retained-bridge rectangle, tape 1010201201012102. -/
theorem rectangle_c16 {F : Type u} (A B : Rev F) (x : F)
    (ha : ∀ u, A.run u ≠ u) (haa : ∀ u, A.run (A.run u) ≠ u)
    (hc : ∀ u, B.run (A.run u)=A.run (B.run u))
    (c0 : B.run x ≠ x) (c1 : B.run x ≠ A.run x) (c2 : B.run x ≠ A.run (A.run x))
    (d1 : A.run (B.run x) ≠ x) (d2 : A.run (A.run (B.run x)) ≠ x) :
    HasCycle A B 16 := by
  let a0 := x
  let a1 := A.run a0
  let a2 := A.run a1
  let b0 := B.run x
  let b1 := A.run b0
  let b2 := A.run b1
  have a01 : a0 ≠ a1 := Ne.symm (ha a0)
  have a02 : a0 ≠ a2 := Ne.symm (haa a0)
  have a12 : a1 ≠ a2 := Ne.symm (ha a1)
  have b01 : b0 ≠ b1 := Ne.symm (ha b0)
  have b02 : b0 ≠ b2 := Ne.symm (haa b0)
  have b12 : b1 ≠ b2 := Ne.symm (ha b1)
  have e00 : a0 ≠ b0 := Ne.symm c0
  have e01 : a0 ≠ b1 := Ne.symm d1
  have e02 : a0 ≠ b2 := Ne.symm d2
  have e10 : a1 ≠ b0 := Ne.symm c1
  have e11 : a1 ≠ b1 := fun e => e00 (A.inj e)
  have e12 : a1 ≠ b2 := fun e => e01 (A.inj e)
  have e20 : a2 ≠ b0 := Ne.symm c2
  have e21 : a2 ≠ b1 := fun e => e10 (A.inj e)
  have e22 : a2 ≠ b2 := fun e => e11 (A.inj e)
  have e : Edge A B (L true a2) (R true b2) := by
    have he : B.run a2 = b2 := (hc a1).trans (congrArg A.run (hc a0))
    rw [← he]
    exact .marked1 a2
  refine ⟨L false a0,
    [R false a1,L false a1,R false a2,L false a2,R true a2,L true a2,R true b2,
      L false b2,R false b2,L false b1,R false b1,L false b0,R true b0,L true a0,R true a0],
    rfl, ?_, ?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,a01,a02,a12,b01,b02,b12,
      e00,e01,e02,e10,e11,e12,e20,e21,e22,
      Ne.symm a01,Ne.symm a02,Ne.symm a12,Ne.symm b01,Ne.symm b02,Ne.symm b12,
      Ne.symm e00,Ne.symm e01,Ne.symm e02,Ne.symm e10,Ne.symm e11,Ne.symm e12,
      Ne.symm e20,Ne.symm e21,Ne.symm e22]
  case refine_2 =>
    exact .step (.marked0 a0) (.step (.inv (.idEdge false a1)) (.step (.marked0 a1)
      (.step (.inv (.idEdge false a2)) (.step (.cross0 a2) (.step (.inv (.idEdge true a2))
      (.step e (.step (.inv (.cross0 b2)) (.step (.idEdge false b2)
      (.step (.inv (.marked0 b1)) (.step (.idEdge false b1) (.step (.inv (.marked0 b0))
      (.step (.cross0 b0) (.step (.inv (.marked1 a0)) (.step (.idEdge true a0)
      (.edge (.inv (.cross0 a0)))))))))))))))))

/-- Exclude 4,8,16 in the retained bridge and get the pointwise
sign conclusion. No parity assumption on the fiber. -/
theorem pointwise_of_no_short_dyadic {F : Type u} (A B : Rev F)
    (dec : ∀ x y : F, Decidable (x=y))
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x)
    (hc : ∀ x, B.run (A.run x)=A.run (B.run x))
    (h4 : ¬HasCycle A B 4) (h8 : ¬HasCycle A B 8) (h16 : ¬HasCycle A B 16) :
    ∀ x, Or (B.run x=A.run x) (B.run x=A.rev x) := by
  intro x
  have haa : ∀ y, A.run (A.run y) ≠ y := fun y e => h4 (period_two_c4 A B y (ha y) e)
  cases dec (B.run x) (A.run x) with
  | isTrue e => exact Or.inl e
  | isFalse c1 =>
    cases dec (A.run (B.run x)) x with
    | isTrue d1 => exact Or.inr ((A.left (B.run x)).symm.trans (congrArg A.rev d1))
    | isFalse d1 =>
      have c2 : B.run x ≠ A.run (A.run x) := fun e => h8 (plus_two_c8 A B x ha (haa x) e)
      have d2 : A.run (A.run (B.run x)) ≠ x := fun e => h8 (minus_two_c8 A B x ha haa e)
      exact False.elim (h16 (rectangle_c16 A B x ha haa hc (hb x) c1 c2 d1 d2))

#print axioms period_two_c4
#print axioms plus_two_c8
#print axioms minus_two_c8
#print axioms rectangle_c16
#print axioms pointwise_of_no_short_dyadic
end OrderTwoSlit
