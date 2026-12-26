import Mathlib
import SccTraceBudget

namespace TraceMatrix
open scoped BigOperators Matrix
open Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev Trace (Q : Type*) (D : ℕ) := Fin D → Q × Q

/-- Alternating product, including one fixed matrix after every variable block.
Take the last fixed matrix to be the identity when the final vector already
represents the full suffix. -/
def alternatingProduct : (D : ℕ) →
    (Fin D → Matrix Q Q ℕ) → (Fin D → Matrix Q Q ℕ) → Matrix Q Q ℕ
  | 0, _, _ => 1
  | D + 1, B, G => B 0 * G 0 *
      alternatingProduct D (fun i => B i.succ) (fun i => G i.succ)

/-- Prefix and gap weights for a fixed sequence of entry/exit states.
For no variable blocks the remaining factor is the ordinary inner product. -/
def fixedWeight : (D : ℕ) →
    (Q → ℕ) → (Fin D → Matrix Q Q ℕ) → (Q → ℕ) → Trace Q D → ℕ
  | 0, L, _, R, _ => L ⬝ᵥ R
  | D + 1, L, G, R, t => L (t 0).1 *
      fixedWeight D (G 0 (t 0).2) (fun i => G i.succ) R (fun i => t i.succ)

private theorem sum_cons {A : Type*} [Fintype A] {D : ℕ} (f : (Fin (D + 1) → A) → ℕ) :
    ∑ t, f t = ∑ a : A, ∑ t : Fin D → A, f (Fin.cons a t) := by
  let e : (Fin (D + 1) → A) ≃ A × (Fin D → A) :=
    { toFun := fun t => (t 0, fun i => t i.succ)
      invFun := fun at₀ => Fin.cons at₀.1 at₀.2
      left_inv := fun t => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨a,t⟩ => by simp }
  calc
    (∑ t, f t) = ∑ at₀ : A × (Fin D → A), f (Fin.cons at₀.1 at₀.2) :=
      Fintype.sum_equiv e _ _ (fun t => by
        change f t = f (e.symm (e t))
        rw [e.symm_apply_apply])
    _ = _ := Fintype.sum_prod_type _


/-- Exact coefficient expansion of an alternating natural-matrix product.
Every trace records its block's two boundary states, not an arbitrary choice
of internal path. All gap/cap multiplicities are retained. -/
theorem score_eq_trace_sum (D : ℕ) (L : Q → ℕ)
    (B G : Fin D → Matrix Q Q ℕ) (R : Q → ℕ) :
    L ⬝ᵥ (alternatingProduct D B G *ᵥ R) =
      ∑ t : Trace Q D, fixedWeight D L G R t * ∏ i, B i (t i).1 (t i).2 := by
  induction D generalizing L with
  | zero => simp [alternatingProduct, fixedWeight]
  | succ n ih =>
    rw [sum_cons]
    rw [alternatingProduct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ, fixedWeight]
    rw [Fintype.sum_prod_type (f := fun pq : Q × Q =>
      ∑ t : Trace Q n, (L pq.1 * fixedWeight n (G 0 pq.2) (fun i => G i.succ) R t) *
        (B 0 pq.1 pq.2 * ∏ i, B i.succ (t i).1 (t i).2))]
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have h := ih (G 0 q) (fun i => B i.succ) (fun i => G i.succ)
    change L p * (B 0 p q *
      ((G 0 q) ⬝ᵥ (alternatingProduct n (fun i => B i.succ) (fun i => G i.succ) *ᵥ R))) = _
    rw [h, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ac_rfl

omit [DecidableEq Q] in
/-- Endpoint certification for the cap of even a zero-block trace. -/
theorem fixedWeight_zero_pos (L R : Q → ℕ) (G : Fin 0 → Matrix Q Q ℕ)
    (t : Trace Q 0) :
    0 < fixedWeight 0 L G R t ↔ ∃ p, 0 < L p ∧ 0 < R p := by
  simp only [fixedWeight, dotProduct]
  constructor
  · intro h
    by_contra! hh
    have hzero (p : Q) : L p * R p = 0 := by
      by_cases hl : 0 < L p
      · have := hh p hl
        rw [show R p = 0 by omega, mul_zero]
      · rw [show L p = 0 by omega, zero_mul]
    simp only [hzero, Finset.sum_const_zero, lt_self_iff_false] at h
  · rintro ⟨p, hp, hq⟩
    exact (Nat.mul_pos hp hq).trans_le
      (Finset.single_le_sum (f := fun q => L q * R q) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p))

omit [DecidableEq Q] in
/-- A nonempty trace separates the first prefix entry from the remaining
fixed gaps and suffix. Useful for support transport without natural weights. -/
theorem fixedWeight_succ_pos (D : ℕ) (L R : Q → ℕ)
    (G : Fin (D+1) → Matrix Q Q ℕ) (t : Trace Q (D+1)) :
    0 < fixedWeight (D+1) L G R t ↔
      0 < L (t 0).1 ∧
        0 < fixedWeight D (G 0 (t 0).2) (fun i => G i.succ) R (fun i => t i.succ) := by
  simp only [fixedWeight, Nat.pos_iff_ne_zero, mul_ne_zero_iff]

/-- The unexpanded matrix expression used by the counting argument. -/
def profileScore (D : ℕ) (L R : Q → ℕ) (G : Fin D → Matrix Q Q ℕ)
    (B : Fin D → ℕ → Matrix Q Q ℕ) (x : Fin D → ℕ) : ℕ :=
  L ⬝ᵥ (alternatingProduct D (fun i => B i (x i)) G *ᵥ R)

section Model

variable {D : ℕ} (L R : Q → ℕ) (G : Fin D → Matrix Q Q ℕ)
  (B : Fin D → ℕ → Matrix Q Q ℕ)
  (sameClass : Q → Q → Prop) [DecidableRel sameClass]

/-- A crossing means that a block enters and leaves different global classes. -/
def crossingSet (t : Trace Q D) : Finset (Fin D) :=
  Finset.univ.filter fun i => ¬sameClass (t i).1 (t i).2

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem mem_crossingSet (t : Trace Q D) (i : Fin D) :
    i ∈ crossingSet sameClass t ↔ ¬sameClass (t i).1 (t i).2 := by
  simp [crossingSet]

/-- Support stability at positive exponents and unit counts within classes give
the matrix instance of the abstract crossing-budget argument. The class
relation needs no axioms here: both required properties are explicit. -/
def model
    (hSupport : ∀ i x p q, 0 < x → (0 < B i x p q ↔ 0 < B i 1 p q))
    (hUnit : ∀ i x p q, 0 < x → sameClass p q → B i x p q ≤ 1) :
    SccTraceBudget.Model D (Trace Q D) :=
  SccTraceBudget.Model.ofSupportAndUnit (fixedWeight D L G R)
    (fun t i x => B i x (t i).1 (t i).2) (crossingSet sameClass)
    (fun t i => 0 < B i 1 (t i).1 (t i).2)
    (fun t i x hx => hSupport i x (t i).1 (t i).2 hx)
    (fun t i hi x hx => hUnit i x (t i).1 (t i).2 hx (by
      simpa [mem_crossingSet] using hi))

variable
  (hSupport : ∀ i x p q, 0 < x → (0 < B i x p q ↔ 0 < B i 1 p q))
  (hUnit : ∀ i x p q, 0 < x → sameClass p q → B i x p q ≤ 1)

theorem model_score_eq (x : Fin D → ℕ) :
    (model L R G B sameClass hSupport hUnit).score x = profileScore D L R G B x := by
  exact (score_eq_trace_sum D L (fun i => B i (x i)) G R).symm

include hSupport hUnit in
/-- The core estimate now holds directly for the original matrix product. -/
theorem profileScore_le_sum_witnesses (d : ℕ) (high low : Fin D → ℕ)
    (hh : ∀ i, 0 < high i) (hl : ∀ i, 0 < low i)
    (hzero : ∀ t : Trace Q D, d ≤ (crossingSet sameClass t).card →
      fixedWeight D L G R t * (∏ i, B i (high i) (t i).1 (t i).2) = 0) :
    profileScore D L R G B high ≤
      ∑ S ∈ SccTraceBudget.Model.smallSets D d,
        profileScore D L R G B (SccTraceBudget.Model.restrictExponents S high low) := by
  simp_rw [← model_score_eq L R G B sameClass hSupport hUnit]
  exact (model L R G B sameClass hSupport hUnit).score_le_sum_witnesses d high low hh hl hzero

include hSupport hUnit in
/-- Matrix-level packaging of the polynomial budget, with sparse profiles
having explicitly bounded total exponent. -/
theorem profileScore_le_degree_budget (d C : ℕ) (hd : 0 < d)
    (hzero : ∀ t : Trace Q D, d ≤ (crossingSet sameClass t).card →
      fixedWeight D L G R t * (∏ i, B i (D+1) (t i).1 (t i).2) = 0)
    (hbudget : ∀ x : Fin D → ℕ, (∀ i, 0 < x i) → (∑ i, x i) ≤ d * D →
      profileScore D L R G B x ≤ C * (D+1)^d) :
    profileScore D L R G B (fun _ => D+1) ≤ C * d * (D+1)^(2*d - 1) := by
  rw [← model_score_eq L R G B sameClass hSupport hUnit]
  apply (model L R G B sameClass hSupport hUnit).score_le_degree_budget d hd
    (fun _ => D+1) (fun _ => 1) (fun _ => Nat.succ_pos D) (fun _ => Nat.one_pos) hzero C
  intro S hS
  rw [model_score_eq]
  apply hbudget
  · intro i
    by_cases hi : i ∈ S <;> simp [SccTraceBudget.Model.restrictExponents, hi]
  · exact SccTraceBudget.Model.sum_restrict_high_one_le S d hS

end Model

#print axioms score_eq_trace_sum
#print axioms fixedWeight_zero_pos
#print axioms fixedWeight_succ_pos
#print axioms model_score_eq
#print axioms profileScore_le_sum_witnesses
#print axioms profileScore_le_degree_budget
end TraceMatrix
