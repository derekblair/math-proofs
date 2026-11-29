import Mathlib
import CoMoMDuality

namespace CoMoMSectorIndices
open scoped BigOperators

/-- A homogeneous exponent vector on n variables, with the degree verified. -/
abbrev DegreeIndex (n p : ℕ) := {a : Fin n →₀ ℕ // a.degree = p}

/-- Finsupp degree indices can be enumerated by the standard finite antidiagonal. -/
noncomputable def exponentAntidiagonal (n p : ℕ) :
    DegreeIndex n p ≃ ↥((Finset.univ : Finset (Fin n)).finsuppAntidiag p) :=
  Equiv.subtypeEquivRight fun a => by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

noncomputable instance degreeIndexFintype (n p : ℕ) : Fintype (DegreeIndex n p) :=
  Fintype.ofEquiv _ (exponentAntidiagonal n p).symm

theorem degreeIndex_card (n p : ℕ) :
    Fintype.card (DegreeIndex n p) = (n+p-1).choose p := by
  rw [Fintype.card_congr (exponentAntidiagonal n p), Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]

/-- The two sector sizes are equal for j>0 and M=p+j. -/
theorem sectorBinomial (j p : ℕ) (hj : 0 < j) :
    (p+j)*(j+p-1).choose p = j*(j+1+p-1).choose p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj)
  have h1 : k.succ+p-1 = p+k := by omega
  have h2 : k.succ+1+p-1 = p+k+1 := by omega
  have h3 : p+k.succ = p+k+1 := by omega
  rw [h1, h2, h3]
  calc
    (p+k+1)*(p+k).choose p = (p+k+1)*(p+k).choose k := by
      rw [Nat.choose_symm_add (a := p) (b := k)]
    _ = (p+k+1).choose (k+1)*(k+1) := Nat.add_one_mul_choose_eq (p+k) k
    _ = k.succ*(p+k+1).choose p := by
      have hs : (p+k+1).choose (k+1) = (p+k+1).choose p :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hs, mul_comm]

abbrev Source (κ : Type*) (j p : ℕ) := κ × DegreeIndex j p
abbrev Target (j p : ℕ) := Fin j × DegreeIndex (j+1) p

theorem sectorIndex_card {κ : Type*} [Fintype κ] (j p : ℕ)
    (hj : 0 < j) (hk : Fintype.card κ = p+j) :
    Fintype.card (Source κ j p) = Fintype.card (Target j p) := by
  simp only [Source, Target, Fintype.card_prod, Fintype.card_fin, degreeIndex_card, hk]
  exact sectorBinomial j p hj

/-- A reindexing of the tensors, not an assertion of coordinatewise identity. -/
noncomputable def sectorIndexEquiv {κ : Type*} [Fintype κ] (j p : ℕ)
    (hj : 0 < j) (hk : Fintype.card κ = p+j) :
    Source κ j p ≃ Target j p :=
  Fintype.equivOfCardEq (sectorIndex_card j p hj hk)

/-- Removing the last coordinate splits its exponent from the old exponent
vector, with the total degree condition preserved exactly. -/
noncomputable def splitExponent (j p : ℕ) :
    DegreeIndex (j+1) p ≃
      {bq : (Fin j → ℕ) × ℕ // (∑ i, bq.1 i) + bq.2 = p} where
  toFun a := ⟨(fun i => a.val i.castSucc, a.val (Fin.last j)), by
    have ht := a.prop
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at ht⟩
  invFun bq := ⟨Finsupp.equivFunOnFinite.symm (Fin.snoc bq.val.1 bq.val.2), by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
    simpa only [Finsupp.coe_equivFunOnFinite_symm, Fin.snoc_castSucc, Fin.snoc_last]
      using bq.prop⟩
  left_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
  right_inv bq := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp
    · simp

/-- The factorial pairing splits by the old multi-index and new exponent. -/
theorem splitExponent_weight (j p : ℕ) (a : DegreeIndex (j+1) p) :
    CoMoMDuality.weight (fun i => a.val i) =
      CoMoMDuality.weight ((splitExponent j p a).val.1) *
        ((splitExponent j p a).val.2).factorial := by
  exact Fin.prod_univ_castSucc (fun i => (a.val i).factorial)

/-- Apply the square weighted-adjoint theorem to two genuinely distinct
equal-cardinality index types, moving only the appropriate axis of each
matrix and the target pairing weights. -/
theorem primalInjectiveOfEquivAdjoint
    {P Q : Type*} [Fintype P] [Fintype Q] (e : P ≃ Q)
    (A : Matrix Q P ℚ) (B : Matrix P Q ℚ) (wa : P → ℚ) (wb : Q → ℚ)
    (ha : ∀ u, wa u ≠ 0) (hb : ∀ v, wb v ≠ 0)
    (h : ∀ u v, A v u * wb v = B u v * wa u)
    (dualInj : Function.Injective B.mulVec) :
    Function.Injective A.mulVec := by
  classical
  let A' : Matrix P P ℚ := fun r u => A (e r) u
  let B' : Matrix P P ℚ := fun u r => B u (e r)
  have hB (v : P → ℚ) :
      B'.mulVec v = B.mulVec (fun q => v (e.symm q)) := by
    funext p
    change (∑ r : P, B p (e r) * v r) = ∑ q : Q, B p q * v (e.symm q)
    apply Fintype.sum_equiv e
    intro r
    rw [e.symm_apply_apply]
  have hB' : Function.Injective B'.mulVec := by
    intro v w hEq
    rw [hB, hB] at hEq
    have hw := dualInj hEq
    funext r
    simpa using congrFun hw (e r)
  have hi : Function.Injective A'.mulVec :=
    CoMoMDuality.primalInjectiveOfAdjoint A' B' wa (fun r => wb (e r))
      ha (fun r => hb (e r)) (fun u r => h u (e r)) hB'
  intro v w heq
  apply hi
  funext r
  exact congrFun heq (e r)

/-- Sector-specific matrix bridge, now requiring the station count rather
than an externally supplied equality of finite dimensions. -/
theorem sectorPrimalInjectiveOfAdjoint {κ : Type*} [Fintype κ] (j p : ℕ)
    (hj : 0 < j) (hk : Fintype.card κ = p+j)
    (A : Matrix (Target j p) (Source κ j p) ℚ)
    (B : Matrix (Source κ j p) (Target j p) ℚ)
    (wa : Source κ j p → ℚ) (wb : Target j p → ℚ)
    (ha : ∀ u, wa u ≠ 0) (hb : ∀ v, wb v ≠ 0)
    (h : ∀ u v, A v u * wb v = B u v * wa u)
    (dualInj : Function.Injective B.mulVec) :
    Function.Injective A.mulVec :=
  primalInjectiveOfEquivAdjoint (sectorIndexEquiv j p hj hk) A B wa wb ha hb h dualInj

#print axioms exponentAntidiagonal
#print axioms degreeIndex_card
#print axioms sectorBinomial
#print axioms sectorIndex_card
#print axioms sectorIndexEquiv
#print axioms splitExponent
#print axioms splitExponent_weight
#print axioms primalInjectiveOfEquivAdjoint
#print axioms sectorPrimalInjectiveOfAdjoint
end CoMoMSectorIndices
