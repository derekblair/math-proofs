import Mathlib.Data.Fin.Basic

namespace MarkedTreeCut

universe u
inductive Branch (L : Type u)
  | leaf (mark : L)
  | fork (left right : Branch L)
variable {L : Type u}

def mismatch (x y : Bool) : Nat := if x = y then 0 else 1

private theorem mismatch_symm (x y : Bool) : mismatch x y = mismatch y x := by
  cases x <;> cases y <;> decide

private theorem mismatch_le_one (x y : Bool) : mismatch x y ≤ 1 := by
  cases x <;> cases y <;> decide

private theorem mismatch_triangle (x y z : Bool) :
    mismatch x z ≤ mismatch x y + mismatch y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- A cut assignment has a side at the root and a count of cut edges below
the root. Leaves are forced to take their mark's side. -/
inductive Realizes (σ : L → Bool) : Branch L → Bool → Nat → Prop
  | leaf (i : L) : Realizes σ (.leaf i) (σ i) 0
  | fork {x y : Branch L} {a b : Bool} {k l : Nat}
      (hₓ : Realizes σ x a k) (hᵧ : Realizes σ y b l) (t : Bool) :
      Realizes σ (.fork x y) t (k + mismatch t a + (l + mismatch t b))

def StemRealizes (σ : L → Bool) (b : Branch L) (p : Bool) (n : Nat) : Prop :=
  ∃ a k, Realizes σ b a k ∧ n = k + mismatch p a

def optimum (σ : L → Bool) : Branch L → Bool → Nat
  | .leaf i, p => mismatch p (σ i)
  | .fork x y, p =>
      min (optimum σ x false + optimum σ y false + mismatch p false)
          (optimum σ x true + optimum σ y true + mismatch p true)

theorem optimum_lower {σ : L → Bool} {b : Branch L} {a : Bool} {k : Nat}
    (h : Realizes σ b a k) (p : Bool) : optimum σ b p ≤ k + mismatch p a := by
  induction h generalizing p with
  | leaf i => simp [optimum]
  | @fork x y a b k l ha hb t ihx ihy =>
    have hx := ihx t
    have hy := ihy t
    cases t
    · simp only [optimum]
      exact le_trans (Nat.min_le_left ..) (by omega)
    · simp only [optimum]
      exact le_trans (Nat.min_le_right ..) (by omega)

theorem optimum_attained (σ : L → Bool) (b : Branch L) (p : Bool) :
    StemRealizes σ b p (optimum σ b p) := by
  induction b generalizing p with
  | leaf i => exact ⟨σ i, 0, .leaf i, by simp [optimum]⟩
  | fork x y ihx ihy =>
    by_cases w : optimum σ x false + optimum σ y false + mismatch p false ≤
                  optimum σ x true + optimum σ y true + mismatch p true
    · obtain ⟨a,k,ha,ka⟩ := ihx false
      obtain ⟨b,l,hb,lb⟩ := ihy false
      refine ⟨false, _, .fork ha hb false, ?_⟩
      rw [optimum, Nat.min_eq_left w, ka, lb]
    · obtain ⟨a,k,ha,ka⟩ := ihx true
      obtain ⟨b,l,hb,lb⟩ := ihy true
      refine ⟨true, _, .fork ha hb true, ?_⟩
      rw [optimum, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge w)), ka, lb]

/-- The root attachment on either side changes the optimum by at most one. -/
theorem optimum_lipschitz (σ : L → Bool) (x : Branch L) (p q : Bool) :
    optimum σ x p ≤ optimum σ x q + 1 := by
  obtain ⟨s,k,h,hq⟩ := optimum_attained σ x q
  have hp := optimum_lower h p
  have he := mismatch_le_one p s
  omega

theorem complement_cost {σ : L → Bool} {x : Branch L} {p : Bool} {n : Nat}
    (h : Realizes σ x p n) : Realizes (fun i => !(σ i)) x (!p) n := by
  have hn (a b : Bool) : mismatch (!a) (!b) = mismatch a b := by
    cases a <;> cases b <;> decide
  induction h with
  | leaf i => exact .leaf i
  | @fork x y a b k l hx hy t ihx ihy =>
    have hh := Realizes.fork ihx ihy (!t)
    rw [hn t a, hn t b] at hh
    exact hh

theorem complement_optimum (σ : L → Bool) (x : Branch L) (p : Bool) :
    optimum (fun i => !(σ i)) x p = optimum σ x (!p) := by
  have hn (a b : Bool) : mismatch (!a) (!b) = mismatch a b := by
    cases a <;> cases b <;> decide
  apply Nat.le_antisymm
  · obtain ⟨s,k,h,hk⟩ := optimum_attained σ x (!p)
    have hb := optimum_lower (complement_cost h) p
    have hm : mismatch p (!s) = mismatch (!p) s := by
      cases p <;> cases s <;> decide
    rw [hm, ← hk] at hb
    exact hb
  · obtain ⟨s,k,h,hk⟩ := optimum_attained (fun i => !(σ i)) x p
    have hh : Realizes σ x (!s) k := by simpa using complement_cost h
    have hb := optimum_lower hh (!p)
    simpa only [hn, hk] using hb

/-- The two rooted branches are joined by one edge, counted once. -/
def GluedRealizes (σ : L → Bool) (x y : Branch L) (n : Nat) : Prop :=
  ∃ a b k l, Realizes σ x a k ∧ Realizes σ y b l ∧ n = k + l + mismatch a b

def gluedOptimum (σ : L → Bool) (x y : Branch L) : Nat :=
  min (optimum σ x false + optimum σ y false)
      (optimum σ x true + optimum σ y true)

theorem glued_optimum_lower {σ : L → Bool} {x y : Branch L} {n : Nat}
    (h : GluedRealizes σ x y n) : gluedOptimum σ x y ≤ n := by
  obtain ⟨a,b,k,l,hx,hy,rfl⟩ := h
  have hx' := optimum_lower hx a
  have hy' := optimum_lower hy a
  have ha : mismatch a a = 0 := by simp [mismatch]
  cases a
  · exact le_trans (Nat.min_le_left ..) (by omega)
  · exact le_trans (Nat.min_le_right ..) (by omega)

theorem glued_optimum_attained (σ : L → Bool) (x y : Branch L) :
    GluedRealizes σ x y (gluedOptimum σ x y) := by
  let p := decide (optimum σ x true + optimum σ y true <
                           optimum σ x false + optimum σ y false)
  have hp : gluedOptimum σ x y = optimum σ x p + optimum σ y p := by
    simp only [gluedOptimum, p]
    by_cases h : optimum σ x true + optimum σ y true <
        optimum σ x false + optimum σ y false
    · rw [decide_eq_true h, Nat.min_eq_right (by omega)]
    · rw [decide_eq_false h, Nat.min_eq_left (by omega)]
  obtain ⟨a,k,ha,hk⟩ := optimum_attained σ x p
  obtain ⟨b,l,hb,hl⟩ := optimum_attained σ y p
  have hExist := glued_optimum_lower
    (show GluedRealizes σ x y (k + l + mismatch a b) from ⟨a,b,k,l,ha,hb,rfl⟩)
  exact ⟨a,b,k,l,ha,hb,by
    have ht := mismatch_triangle a p b
    rw [mismatch_symm a p] at ht
    omega⟩

theorem glued_cut_threshold (σ : L → Bool) (x y : Branch L) (k : Nat) :
    (∀ n, GluedRealizes σ x y n → k ≤ n) ↔
      k ≤ optimum σ x false + optimum σ y false ∧
      k ≤ optimum σ x true + optimum σ y true := by
  constructor
  · intro h
    exact Nat.le_min.mp (h _ (glued_optimum_attained σ x y))
  · intro h n hn
    exact le_trans (Nat.le_min.mpr h) (glued_optimum_lower hn)

/-- Saturating a child cut value at k does not affect a parent value
saturated at k. -/
theorem clip_add (k x y : Nat) :
    min k (min k x + min k y) = min k (x + y) := by omega

theorem clip_min (k x y : Nat) :
    min k (min x y) = min (min k x) (min k y) := by omega

def envelope (k : Nat) (σ : L → Bool) (x : Branch L) : Nat × Nat :=
  (min k (optimum σ x false), min k (optimum σ x true))

def mergeEnvelope (k : Nat) (u v : Nat × Nat) : Nat × Nat :=
  let l := u.1 + v.1
  let r := u.2 + v.2
  (min k (min l (1 + r)), min k (min (1 + l) r))

theorem envelope_fork (k : Nat) (σ : L → Bool) (x y : Branch L) :
    envelope k σ (.fork x y) = mergeEnvelope k (envelope k σ x) (envelope k σ y) := by
  apply Prod.ext <;> simp only [envelope, mergeEnvelope, optimum, mismatch,
    Bool.false_eq_true, Bool.true_eq_false, if_false, if_pos, Nat.add_zero] <;> omega

theorem envelope_glue (k : Nat) (σ : L → Bool) (x y : Branch L) :
    (∀ n, GluedRealizes σ x y n → k ≤ n) ↔
      k ≤ (envelope k σ x).1 + (envelope k σ y).1 ∧
      k ≤ (envelope k σ x).2 + (envelope k σ y).2 := by
  rw [glued_cut_threshold]
  dsimp only [envelope]
  omega

theorem envelope_lipschitz (k : Nat) (σ : L → Bool) (x : Branch L) :
    (envelope k σ x).1 ≤ 1 + (envelope k σ x).2 ∧
    (envelope k σ x).2 ≤ 1 + (envelope k σ x).1 := by
  have h := optimum_lipschitz σ x false true
  have j := optimum_lipschitz σ x true false
  dsimp only [envelope]
  omega

/-- Two incomparable integer cut pairs in the unit diagonal strip
are neighboring crossed pairs. Thus a Pareto frontier has at most two
members, and any two-member frontier has this shape. -/
theorem incomparable_pair (a b c d : Nat)
    (h₁ : b ≤ a+1) (h₂ : c ≤ d+1) (h₃ : a<c) (h₄ : d<b) :
    b = a+1 ∧ c = a+1 ∧ d = a := by omega

theorem fork_monotone (k : Nat)
    {a b c d : Nat × Nat}
    (ha₁ : a.1 ≤ c.1) (ha₂ : a.2 ≤ c.2)
    (hb₁ : b.1 ≤ d.1) (hb₂ : b.2 ≤ d.2) :
    (mergeEnvelope k a b).1 ≤ (mergeEnvelope k c d).1 ∧
    (mergeEnvelope k a b).2 ≤ (mergeEnvelope k c d).2 := by
  simp only [mergeEnvelope]
  omega

#print axioms optimum_lower
#print axioms optimum_attained
#print axioms complement_optimum
#print axioms optimum_lipschitz
#print axioms glued_cut_threshold
#print axioms envelope_fork
#print axioms envelope_glue
#print axioms envelope_lipschitz
#print axioms incomparable_pair
#print axioms fork_monotone

end MarkedTreeCut
