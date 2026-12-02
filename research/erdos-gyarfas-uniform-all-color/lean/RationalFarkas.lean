import Std

namespace RationalFarkas

universe u v w
variable {V : Type u} {E : Type v} {I : Type w}

/-- An explicit finite sum over the supplied index list. -/
def sum {T : Type u} : List T → (T → Rat) → Rat
  | [], _ => 0
  | t :: ts, f => f t + sum ts f

@[simp] theorem sum_nil {T : Type u} (f : T → Rat) : sum [] f = 0 := rfl

@[simp] theorem sum_cons {T : Type u} (t : T) (ts : List T) (f : T → Rat) :
    sum (t :: ts) f = f t + sum ts f := rfl

private theorem rat_add_mono {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  calc
    a + c ≤ a + d := Rat.add_le_add_left.mpr hcd
    _ ≤ b + d := by
      rw [Rat.add_comm a d, Rat.add_comm b d]
      exact Rat.add_le_add_left.mpr hab

theorem sum_congr {T : Type u} (L : List T) (f g : T → Rat)
    (h : ∀ t ∈ L, f t = g t) : sum L f = sum L g := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    rw [sum_cons, sum_cons, h t (by simp), ih (fun s hs => h s (by simp [hs]))]

theorem sum_mono {T : Type u} (L : List T) (f g : T → Rat)
    (h : ∀ t ∈ L, f t ≤ g t) : sum L f ≤ sum L g := by
  induction L with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    exact rat_add_mono (h t (by simp)) (ih (fun s hs => h s (by simp [hs])))

@[simp] theorem sum_zero {T : Type u} (L : List T) : sum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons t ts ih => rw [sum_cons, ih, Rat.zero_add]

private theorem sum_add {T : Type u} (L : List T) (f g : T → Rat) :
    sum L (fun x => f x + g x) = sum L f + sum L g := by
  induction L with
  | nil => simp [Rat.zero_add]
  | cons t ts ih =>
    simp only [sum_cons, ih]
    rw [Rat.add_assoc (f t), ← Rat.add_assoc (g t), Rat.add_comm (g t),
      Rat.add_assoc (sum ts f), ← Rat.add_assoc (f t)]

private theorem sum_mul_left {T : Type u} (L : List T) (f : T → Rat) (a : Rat) :
    sum L (fun t => a * f t) = a * sum L f := by
  induction L with
  | nil => simp [Rat.mul_zero]
  | cons t ts ih =>
    rw [sum_cons, sum_cons, Rat.mul_add, ← ih]

private theorem sum_mul_right {T : Type u} (L : List T) (f : T → Rat) (a : Rat) :
    sum L (fun t => f t * a) = sum L f * a := by
  induction L with
  | nil => simp [Rat.zero_mul]
  | cons t ts ih =>
    rw [sum_cons, sum_cons, Rat.add_mul, ← ih]

theorem sum_swap {T : Type u} {S : Type v}
    (L : List T) (K : List S) (f : T → S → Rat) :
    sum L (fun t => sum K (f t)) = sum K (fun s => sum L (fun t => f t s)) := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [sum_cons]
    rw [sum_add, ih]

/-- An inequality reverses when multiplied by a nonpositive rational. -/
theorem mul_flip_of_nonpos {a b l : Rat} (hab : a ≤ b) (hl : l ≤ 0) :
    l * b ≤ l * a := by
  have hp : 0 ≤ -l := by
    simpa only [Rat.neg_zero] using Rat.neg_le_neg hl
  have h := Rat.mul_le_mul_of_nonneg_left hab hp
  rw [Rat.neg_mul, Rat.neg_mul] at h
  simpa only [Rat.neg_neg] using Rat.neg_le_neg h

def dot (J : List V) (a x : V → Rat) : Rat :=
  sum J (fun j => a j * x j)

private theorem dot_add (J : List V) (f g x : V → Rat) :
    dot J (fun j => f j + g j) x = dot J f x + dot J g x := by
  unfold dot
  simp only [Rat.add_mul]
  exact sum_add J _ _

theorem dot_sum_rows {R : Type w} (J : List V) (L : List R)
    (A : R → V → Rat) (y : R → Rat) (x : V → Rat) :
    dot J (fun j => sum L (fun r => y r * A r j)) x =
      sum L (fun r => y r * dot J (A r) x) := by
  unfold dot
  calc
    _ = sum J (fun j => sum L (fun r => y r * (A r j * x j))) := by
      apply sum_congr
      intro j _
      rw [← sum_mul_right]
      apply sum_congr
      intro r _
      exact Rat.mul_assoc _ _ _
    _ = sum L (fun r => sum J (fun j => y r * (A r j * x j))) := sum_swap J L _
    _ = _ := by
      apply sum_congr
      intro r _
      exact sum_mul_left J _ _

/-- Two disjoint row index types describe equality and upper inequality rows.
Only entries in the supplied lists are ever used. -/
structure Model (V : Type u) (E : Type v) (I : Type w) where
  vars : List V
  eqRows : List E
  leRows : List I
  A : E → V → Rat
  C : I → V → Rat
  b : E → Rat
  d : I → Rat

def Feasible (M : Model V E I) (x : V → Rat) : Prop :=
  (∀ j ∈ M.vars, 0 ≤ x j) ∧
  (∀ r ∈ M.eqRows, dot M.vars (M.A r) x = M.b r) ∧
  (∀ r ∈ M.leRows, dot M.vars (M.C r) x ≤ M.d r)

def combined (M : Model V E I) (y : E → Rat) (l : I → Rat) (j : V) : Rat :=
  sum M.eqRows (fun r => y r * M.A r j) + sum M.leRows (fun r => l r * M.C r j)

def bound (M : Model V E I) (y : E → Rat) (l : I → Rat) : Rat :=
  sum M.eqRows (fun r => y r * M.b r) + sum M.leRows (fun r => l r * M.d r)

/-- Equality multipliers are unrestricted. Upper-inequality multipliers
are nonpositive. The certified lower bound is the weighted RHS. -/
theorem objective_ge_bound (M : Model V E I) (x obj : V → Rat)
    (y : E → Rat) (l : I → Rat) (hx : Feasible M x)
    (hsign : ∀ r ∈ M.leRows, l r ≤ 0)
    (hcoeff : ∀ j ∈ M.vars, combined M y l j ≤ obj j) :
    bound M y l ≤ dot M.vars obj x := by
  have heq : sum M.eqRows (fun r => y r * M.b r) =
      sum M.eqRows (fun r => y r * dot M.vars (M.A r) x) := by
    apply sum_congr
    intro r hr
    rw [hx.2.1 r hr]
  have hineq : sum M.leRows (fun r => l r * M.d r) ≤
      sum M.leRows (fun r => l r * dot M.vars (M.C r) x) := by
    apply sum_mono
    intro r hr
    exact mul_flip_of_nonpos (hx.2.2 r hr) (hsign r hr)
  have hsame : bound M y l ≤ dot M.vars (combined M y l) x := by
    unfold bound combined
    rw [dot_add, dot_sum_rows, dot_sum_rows, ← heq]
    exact Rat.add_le_add_left.mpr hineq
  apply Rat.le_trans hsame
  unfold dot
  apply sum_mono
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_right (hcoeff j hj) (hx.1 j hj)

/-- Farkas infeasibility test, the zero-objective case. -/
theorem infeasible (M : Model V E I) (y : E → Rat) (l : I → Rat)
    (hsign : ∀ r ∈ M.leRows, l r ≤ 0)
    (hcoeff : ∀ j ∈ M.vars, combined M y l j ≤ 0)
    (hRhs : 0 < bound M y l) :
    ¬ ∃ x, Feasible M x := by
  rintro ⟨x,hx⟩
  have h := objective_ge_bound M x (fun _ => 0) y l hx hsign hcoeff
  simp only [dot, Rat.zero_mul, sum_zero] at h
  exact (Rat.not_lt.mpr h) hRhs

/-- A literal finite-dimensional model lists every row and variable
exactly once, removing any witness-list convention from the caller. -/
def finModel (nv ne ni : Nat) (A : Fin ne → Fin nv → Rat)
    (C : Fin ni → Fin nv → Rat) (b : Fin ne → Rat) (d : Fin ni → Rat) :
    Model (Fin nv) (Fin ne) (Fin ni) where
  vars := List.finRange nv
  eqRows := List.finRange ne
  leRows := List.finRange ni
  A := A
  C := C
  b := b
  d := d

theorem fin_objective_ge_bound (nv ne ni : Nat)
    (A : Fin ne → Fin nv → Rat) (C : Fin ni → Fin nv → Rat)
    (b : Fin ne → Rat) (d : Fin ni → Rat) (x obj : Fin nv → Rat)
    (y : Fin ne → Rat) (l : Fin ni → Rat)
    (hNonnegative : ∀ j, 0 ≤ x j)
    (hEq : ∀ r, dot (List.finRange nv) (A r) x = b r)
    (hLe : ∀ r, dot (List.finRange nv) (C r) x ≤ d r)
    (hSign : ∀ r, l r ≤ 0)
    (hCoeff : ∀ j, combined (finModel nv ne ni A C b d) y l j ≤ obj j) :
    bound (finModel nv ne ni A C b d) y l ≤ dot (List.finRange nv) obj x :=
  objective_ge_bound _ _ _ _ _
    ⟨fun j _ => hNonnegative j, fun r _ => hEq r, fun r _ => hLe r⟩
    (fun r _ => hSign r) (fun j _ => hCoeff j)

#print axioms mul_flip_of_nonpos
#print axioms dot_sum_rows
#print axioms objective_ge_bound
#print axioms infeasible
#print axioms fin_objective_ge_bound


theorem fin_infeasible (nv ne ni : Nat)
    (A : Fin ne → Fin nv → Rat) (C : Fin ni → Fin nv → Rat)
    (b : Fin ne → Rat) (d : Fin ni → Rat)
    (y : Fin ne → Rat) (l : Fin ni → Rat)
    (hSign : ∀ r, l r ≤ 0)
    (hCoeff : ∀ j, combined (finModel nv ne ni A C b d) y l j ≤ 0)
    (hRhs : 0 < bound (finModel nv ne ni A C b d) y l) :
    ¬ ∃ x : Fin nv → Rat,
      (∀ j, 0 ≤ x j) ∧
      (∀ r, dot (List.finRange nv) (A r) x = b r) ∧
      (∀ r, dot (List.finRange nv) (C r) x ≤ d r) := by
  rintro ⟨x,h0,h1,h2⟩
  exact infeasible _ y l (fun r _ => hSign r) (fun j _ => hCoeff j) hRhs
    ⟨x, fun j _ => h0 j, fun r _ => h1 r, fun r _ => h2 r⟩

/-- A tiny exact regression: x₀+x₁=1, x₀≤1/3, hence x₁≥2/3. -/
def twoVariable : Model (Fin 2) (Fin 1) (Fin 1) :=
  finModel 2 1 1 (fun _ _ => 1) (fun _ j => if j.val = 0 then 1 else 0)
    (fun _ => 1) (fun _ => (1 : Rat)/3)

def secondCoordinate (j : Fin 2) : Rat := if j.val = 1 then 1 else 0

theorem twoVariable_example (x : Fin 2 → Rat) (hx : Feasible twoVariable x) :
    (2 : Rat)/3 ≤ dot twoVariable.vars secondCoordinate x := by
  have cert := objective_ge_bound twoVariable x secondCoordinate
    (fun _ => 1) (fun _ => -1) hx (by decide +kernel) (by decide +kernel)
  have hb : bound twoVariable (fun _ => 1) (fun _ => -1) = (2 : Rat)/3 := by decide +kernel
  rwa [hb] at cert

/-- An inconsistent exact regression: x₀=2 and x₀≤1. -/
def incompatible : Model (Fin 1) (Fin 1) (Fin 1) :=
  finModel 1 1 1 (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => 2) (fun _ => 1)

theorem incompatible_example : ¬ ∃ x, Feasible incompatible x :=
  infeasible incompatible (fun _ => 1) (fun _ => -1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms fin_infeasible
#print axioms twoVariable_example
#print axioms incompatible_example

end RationalFarkas
