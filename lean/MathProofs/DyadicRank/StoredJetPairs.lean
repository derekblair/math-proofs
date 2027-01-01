import MathProofs.DyadicRank.StoredJetSieve
import MathProofs.DyadicRank.PairProfiles

/-! Relate the continuation specification to the literal signed
injection polynomial, including both endpoint roles. No test on the
number of allowed images is needed at a pair. -/
noncomputable section
namespace DyadicRank.StoredJet
open Finset Sieve.Pinned
open scoped Classical
variable {n p : ℕ} {K : Type} [CommRing K]

def ends (v : Role p × Fin n → K) (x y : Fin n) :=
  if x ≠ y then v (.inl false,x) * v (.inl true,y) else 0

def mids (v : Role p × Fin n → K) (i : Fin p) (a : Fin n) :=
  v (.inr i,a)

theorem restricted_product (s : Finset (Fin n)) (w : Fin p → Fin n → K)
    (f : Fin p → Fin n) :
    (∏ i, restrictRow s (w i) (f i)) =
      if ∀ i, f i ∈ s then ∏ i, w i (f i) else 0 := by
  split
  next h => simp [restrictRow,h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [restrictRow,hi])

theorem pair (N : Fin n → List (Fin n)) (v : Role p × Fin n → K) (x y : Fin n) :
    ends v x y * injSum (fun i => restrictRow (allowed N x y) (mids v i)) =
      ∑ f : Fin p → Fin n, term N v x y f := by
  rw [injSum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [restricted_product]
  by_cases hxy : x ≠ y
  · by_cases hf : Function.Injective f
    · by_cases hs : ∀ i, f i ∈ allowed N x y <;> simp [ends,term,hxy,hf,hs,mids]
    · simp [ends,term,hxy,hf]
  · simp [ends,term,hxy]

theorem literal (N : Fin n → List (Fin n)) (v : Role p × Fin n → K)
    (F : List (Fin n → K) → K)
    (hF : ∀ zs, F zs = ∑ x, ∑ y, ends v x y * independent (allowed N x y) zs) :
    eliminate p (mids v) F = ∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f := by
  rw [eliminate_eq (allowed N) (mids v) (ends v) F hF]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => pair N v x y

end DyadicRank.StoredJet
