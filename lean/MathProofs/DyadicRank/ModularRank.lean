import MathProofs.DyadicRank.Gram
import MathProofs.DyadicRank.RowScan
import Mathlib.Algebra.Field.ZMod

/-! Deterministic rank and independent original rows from small prime fields.
No determinant, rank promise, or good characteristic is an input. -/
noncomputable section
namespace DyadicRank.Pivot
open Matrix Finset

variable {I J : Type} [Fintype I] [Fintype J]

def over (K : Type) [Ring K] (A : Matrix I J ℤ) := A.map (fun x => (x : K))

/-- A nonzero maximal minor after reduction lifts to a nonzero rational minor. -/
theorem reduction_le (A : Matrix I J ℤ) (p : ℕ) [Fact p.Prime] :
    (over (ZMod p) A).rank ≤ (over ℚ A).rank := by
  classical
  obtain ⟨i,j,h⟩ := witness (over (ZMod p) A)
  let B := A.submatrix i j
  have hz : B.det ≠ 0 := by
    intro e
    apply h
    change (over (ZMod p) B).det = 0
    exact (Int.cast_det _).symm.trans (by rw [e, Int.cast_zero])
  have hn : ((over ℚ A).submatrix i j).det ≠ 0 := by
    change (over ℚ B).det ≠ 0
    rw [show (over ℚ B).det = (B.det : ℚ) from (Int.cast_det B).symm]
    exact_mod_cast hz
  have he := rank_of_det_ne_zero hn
  rw [Fintype.card_fin] at he
  exact he.ge.trans (rank_submatrix_le _ _ _)

theorem detects (A : Matrix I J ℤ) (W : ℕ) (hw : 1 ≤ W)
    (ha : ∀ i j, |A i j| ≤ W) :
    ∃ p ∈ moduli 1 (Gram.cap (Fintype.card I) W),
      ∃ _h : Fact p.Prime, (over (ZMod p) A).rank = (over ℚ A).rank := by
  classical
  let B := Gram.cap (Fintype.card I) W
  let ps := moduli 1 B
  obtain ⟨i,j,h⟩ := witness (over ℚ A)
  let U := A.submatrix i j
  have hn : U.det ≠ 0 := by
    intro e
    apply h
    change (over ℚ U).det = 0
    exact (Int.cast_det _).symm.trans (by rw [e, Int.cast_zero])
  have hb : |U.det| ≤ B := by
    have hu := Gram.det_bound U W (fun x y => ha (i x) (j y))
    rw [Fintype.card_fin] at hu
    have hm := rank_le_card_height (over ℚ A)
    exact hu.trans (Int.ofNat_le.mpr (Nat.mul_le_mul (Nat.factorial_le hm)
      (pow_le_pow_right₀ hw hm)))
  obtain ⟨_,hc,hp,hs⟩ := moduli_spec 1 B Nat.one_pos
  have he : ∃ p ∈ ps, (U.det : ZMod p) ≠ 0 := by
    by_contra! hz
    have hd : ∀ p ∈ ps, p ≠ 0 := fun p h => (hp p h).1.ne_zero
    have h₁ := signedCRT_exact ps hc hd B hs (fun p => (0 : ZMod p)) U.det hb
      (fun p h => (hz p h).symm)
    have h₀ := signedCRT_exact ps hc hd B hs (fun p => (0 : ZMod p)) 0
      (by simp) (by simp)
    exact hn (h₁.symm.trans h₀)
  obtain ⟨p,hm,hz⟩ := he
  let inst : Fact p.Prime := ⟨(hp p hm).1⟩
  refine ⟨p,hm,inferInstance,le_antisymm (reduction_le A p) ?_⟩
  have hm' : ((over (ZMod p) A).submatrix i j).det ≠ 0 := by
    change (over (ZMod p) U).det ≠ 0
    exact fun h => hz ((Int.cast_det U).trans h)
  have ht := rank_of_det_ne_zero hm'
  rw [Fintype.card_fin] at ht
  exact ht.ge.trans (rank_submatrix_le _ _ _)

variable [DecidableEq I]

def tryPrime (A : Matrix I J ℤ) (p : ℕ) : Finset I :=
  if h : Nat.Prime p then
    letI : Fact p.Prime := ⟨h⟩
    selectRows (over (ZMod p) A)
  else ∅

def best (A : Matrix I J ℤ) : List ℕ → Finset I
  | [] => ∅
  | p :: ps =>
    let a := tryPrime A p
    let b := best A ps
    if b.card ≤ a.card then a else b

private theorem best_ge (A : Matrix I J ℤ) (ps : List ℕ) {p : ℕ} (h : p ∈ ps) :
    (tryPrime A p).card ≤ (best A ps).card := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    simp only [best]
    rcases List.mem_cons.mp h with rfl | h
    · split <;> omega
    · have := ih h
      split <;> omega

private theorem best_sound (A : Matrix I J ℤ) (ps : List ℕ) :
    (best A ps).card ≤ (rows (over ℚ A) (best A ps)).rank := by
  induction ps with
  | nil => simp [best]
  | cons p ps ih =>
    by_cases h₀ : (best A ps).card ≤ (tryPrime A p).card
    · have e : best A (p :: ps) = tryPrime A p := by simp [best, h₀]
      rw [e]
      by_cases hp : p.Prime
      · let inst : Fact p.Prime := ⟨hp⟩
        rw [tryPrime, dite_eq_left hp]
        let M := over (ZMod p) A
        let s := selectRows M
        have h : s.card = (rows M s).rank := (selected M).1.trans (selected M).2.symm
        exact h.le.trans (reduction_le (rows A s) p)
      · simp [tryPrime, hp]
    · have e : best A (p :: ps) = best A ps := by simp [best, h₀]
      rw [e]
      exact ih

def modularRows (A : Matrix I J ℤ) (W : ℕ) :=
  best A (moduli 1 (Gram.cap (Fintype.card I) W))

theorem modularRows_spec (A : Matrix I J ℤ) (W : ℕ) (hw : 1 ≤ W)
    (ha : ∀ i j, |A i j| ≤ W) :
    let s := modularRows A W
    s.card = (over ℚ A).rank ∧ (rows (over ℚ A) s).rank = (over ℚ A).rank := by
  obtain ⟨p,hm,hh,he⟩ := detects A W hw ha
  let inst := hh
  have h := best_ge A _ hm
  rw [tryPrime, dite_eq_left hh.out, (selected _).1, he] at h
  have hs := best_sound A (moduli 1 (Gram.cap (Fintype.card I) W))
  have ht : (rows (over ℚ A) (modularRows A W)).rank ≤ (over ℚ A).rank :=
    rank_submatrix_le _ _ _
  exact ⟨le_antisymm (hs.trans ht) h, le_antisymm ht (h.trans hs)⟩

end DyadicRank.Pivot
