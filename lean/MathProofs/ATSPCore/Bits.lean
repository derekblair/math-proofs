import MathProofs.ATSPCore.History

/-! A bit budget for all dual labels and all candidate slacks at
every boundary scan, including searches with no perfect matching. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V I : Type} {R U : Finset V} {w : Table V}

def scanBits (r u b : ℕ) := 2*(r*(u+1))+u+b+3

lemma exp_bound (r u b : ℕ) :
    3*((4:ℤ)^(r*(u+1))*((u+1:ℤ)*2^b)) < 2^scanBits r u b := by
  have base : (u+1:ℤ) ≤ 2^u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ,Nat.cast_succ]
      omega
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right base
    (show 0 ≤ (2:ℤ)^b by positivity)) (show 0 ≤ (4:ℤ)^(r*(u+1)) by positivity)
  rw [scanBits,pow_add,pow_add,pow_add,pow_mul (2:ℤ) 2]
  norm_num
  nlinarith [show 0 < (4:ℤ)^(r*(u+1)) * (2^u * 2^b) by positivity]

theorem scan_bounds (b : ℕ) (price : Priced R U w (2^b)) {z : Tree V}
    (hz : z ∈ history w U R.toList) :
    let K := (2:ℤ)^scanBits R.card U.card b
    ∀ x ∈ R, ∀ y ∈ U, |z.d.p x| < K ∧ |z.d.q y| < K ∧
      |z.d.p x + z.d.q y| < K ∧ |slack w z (x,y)| < K := by
  have h := history_bound price (by positivity) (nodup_toList R) (by simp) z hz
  rw [length_toList] at h
  have upper := exp_bound R.card U.card b
  have low : (2:ℤ)^b ≤ 4^(R.card*(U.card+1))*((U.card+1:ℤ)*2^b) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact le_mul_of_one_le_left (by positivity) (by omega)
  intro K x hx y hy
  have p := abs_le.mp (h.1 x hx)
  have q := abs_le.mp (h.2 y hy)
  have c := abs_le.mp (price x hx y hy)
  dsimp only [K,slack]
  simp only [abs_lt]
  omega

theorem edge_scans [Fintype I] {N : Network V I} (b : ℕ) (h : Bounded N (2^b))
    (P : Parts V) (A : Finset I) (H : Finset V) (r : V → Option I) (t : V → V) :
    let w := edgeCost N P A H r t
    let log := history w P.U P.R.toList
    log.length ≤ P.R.card*(P.U.card+1) ∧
    ∀ z ∈ log, ∀ x ∈ P.R, ∀ y ∈ P.U,
      |slack w z (x,y)| < 2^scanBits P.R.card P.U.card (b+1) := by
  refine ⟨by simpa using history_length (edgeCost N P A H r t) P.U (nodup_toList P.R),?_⟩
  intro z hz x hx y hy
  have price := edge_bound h P A H r t
  rw [← pow_succ'] at price
  exact (scan_bounds (b+1) price hz x hx y hy).2.2.2

end ATSPCore.Hungarian
