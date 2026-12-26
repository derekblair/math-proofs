import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Ring

open scoped BigOperators Function
set_option linter.unusedSectionVars false

namespace CoMoMContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev State (ι : Type*) := (ι → ℕ) → ℚ

def e (r : ι) : ι → ℕ := fun i => if i = r then 1 else 0

def deg (a : ι → ℕ) : ℕ := ∑ i, a i

noncomputable def trans (c : ℚ) (b : ι → ℕ) : Module.End ℚ (State ι) where
  toFun := fun f a => c * f (a + b)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [smul_eq_mul, mul_left_comm]

theorem trans_mul (c d : ℚ) (a b : ι → ℕ) :
    trans c a * trans d b = trans (c*d) (a+b) := by
  ext f x
  change c * (d * f ((x + a) + b)) = (c*d) * f (x + (a+b))
  rw [add_assoc, mul_assoc]

theorem trans_comm (c d : ℚ) (a b : ι → ℕ) :
    Commute (trans c a) (trans d b) := by
  rw [Commute, SemiconjBy, trans_mul, trans_mul, mul_comm c d, add_comm a b]

theorem trans_pow (c : ℚ) (a : ι → ℕ) (n : ℕ) :
    (trans c a)^n = trans (c^n) (n • a) := by
  induction n with
  | zero => ext f x; simp [trans]
  | succ n ih => rw [pow_succ, ih, trans_mul, pow_succ, succ_nsmul]

noncomputable def S (D : ι → ℚ) : Module.End ℚ (State ι) :=
  ∑ r, trans (D r) (e r)

theorem sumTrans (D : ι → ℚ) (s : Finset ι) (k : ι → ℕ)
    (h : (s : Set ι).Pairwise (Commute on fun i => (trans (D i) (e i)) ^ k i)) :
    s.noncommProd (fun i => (trans (D i) (e i)) ^ k i) h =
      trans (∏ i ∈ s, D i ^ k i) (∑ i ∈ s, k i • e i) := by
  induction s using Finset.cons_induction with
  | empty => ext f x; simp [trans]
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, ih, trans_pow, Finset.prod_cons, Finset.sum_cons, trans_mul]

theorem sumUnits (k : ι → ℕ) : (∑ i, k i • e i) = k := by
  ext r
  simp only [Finset.sum_apply, nsmul_eq_mul]
  simp [e, mul_ite]

theorem contractExpansion (D : ι → ℚ) (f : State ι) (a : ι → ℕ) (j : ℕ) :
    ((S D)^j) f a = ∑ k ∈ Finset.piAntidiag Finset.univ j,
      (Nat.multinomial Finset.univ k : ℚ) * (∏ i, D i ^ k i) * f (a+k) := by
  unfold S
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute _ _ (by
    intro i hi r hr hir
    exact trans_comm _ _ _ _)]
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [sumTrans, sumUnits]
  simp [trans, mul_assoc]

theorem deg_add (a b : ι → ℕ) : deg (a+b) = deg a + deg b := by
  simp [deg, Finset.sum_add_distrib]

theorem deg_unit (r : ι) : deg (e r) = 1 := by
  simp [deg, e]

theorem contractCE (D : ι → ℚ) (f : State ι) (M : ℕ)
    (ce : ∀ a, deg a < M → f a = ∑ r, D r * f (a + e r))
    (j : ℕ) (a : ι → ℕ) (h : deg a + j ≤ M) :
    ((S D)^j) f a = f a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    change (S D) (((S D)^j) f) a = f a
    unfold S
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    change (∑ r, D r * ((S D)^j) f (a + e r)) = f a
    rw [ce a (by omega)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [ih (a + e r) (by rw [deg_add, deg_unit]; omega)]

def supp (a : ι → ℕ) : Finset ι := Finset.univ.filter (fun r => a r ≠ 0)

theorem supp_add (a b : ι → ℕ) : supp (a+b) = supp a ∪ supp b := by
  ext r
  by_cases h : a r = 0 <;> simp [supp, Nat.add_eq_zero_iff, h]

/-- In a descending-support argument, only increments using the existing
support of the state survive at total population M. -/
theorem sectorExpansion (D : ι → ℚ) (f : State ι) (M : ℕ)
    (ce : ∀ a, deg a < M → f a = ∑ r, D r * f (a + e r))
    (a : ι → ℕ) (j : ℕ) (h : deg a + j = M)
    (vanish : ∀ b, deg b = M → supp a ⊂ supp b → f b = 0) :
    f a = ∑ k ∈ (Finset.piAntidiag Finset.univ j).filter (fun k => supp k ⊆ supp a),
      (Nat.multinomial Finset.univ k : ℚ) * (∏ i, D i ^ k i) * f (a+k) := by
  rw [← contractCE D f M ce j a h.le, contractExpansion, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hsub : supp k ⊆ supp a
  · simp [hsub]
  · have hdeg : deg k = j := (Finset.mem_piAntidiag.mp hk).1
    have hstrict : supp a ⊂ supp (a+k) := by
      rw [supp_add, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro he
      exact hsub (he.symm ▸ Finset.subset_union_right)
    have hz := vanish (a+k) (by rw [deg_add, hdeg, h]) hstrict
    simp [hsub, hz]

/-- Apply a population equation at a predecessor of the state.  The marked
coordinate remains in the terminal support even if it vanishes in the
predecessor state. -/
theorem sectorPopulation {κ : Type*} [Fintype κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a + e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a + e r)) = 0)
    (a : ι → ℕ) (j : ℕ) (h : deg a + j = M)
    (vanish : ∀ k b, deg b = M → supp a ⊂ supp b → f k b = 0)
    (r : ι) (hr : r ∈ supp a) :
    (∑ k, m k * D k r *
      (∑ b ∈ (Finset.piAntidiag Finset.univ j).filter (fun b => supp b ⊆ supp a),
        (Nat.multinomial Finset.univ b : ℚ) * (∏ i, D k i ^ b i) * f k (a+b))) = 0 := by
  have hpos : a r ≠ 0 := by simpa [supp] using hr
  have eq : (a - e r) + e r = a := by
    ext i
    by_cases hi : i = r
    · subst i
      change (a r - e r r) + e r r = a r
      simp only [e, ite_true]
      omega
    · change (a i - e r i) + e r i = a i
      simp [e, hi]
  have hdeg : deg (a - e r) < M := by
    have hh := congrArg deg eq
    rw [deg_add, deg_unit] at hh
    omega
  have hp := pc (a - e r) r hdeg
  rw [eq] at hp
  have hh (k : κ) := sectorExpansion (D k) (f k) M (ce k) a j h (vanish k)
  calc
    _ = ∑ k, m k * D k r * f k a := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hh k]
    _ = 0 := hp

end CoMoMContraction

#print axioms CoMoMContraction.contractExpansion

#print axioms CoMoMContraction.sectorExpansion

#print axioms CoMoMContraction.sectorPopulation
