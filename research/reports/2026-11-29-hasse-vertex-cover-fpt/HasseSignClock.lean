import HasseArithmeticCell
import HasseDifferences

/-! Only the ordinary determinant sign can distinguish two positive
points in a successor clock. A finite row of signed forward differences
at a proposed threshold suffices to settle the entire tail. -/
namespace HasseCounting.Stack
open Differences Odometer
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

namespace Det

private theorem diag_difference (A : ℕ → ℕ → ℕ → ℤ)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j)
    (xs : List ℕ) (k a : ℕ) :
    difference (xs.length+1) (fun b => diag (A b) k xs) a = 0 := by
  induction xs generalizing k a with
  | nil => simp [difference,diag]
  | cons i xs ih =>
    let f := fun b => A b i k
    let g := fun b => diag (A b) (k+1) xs
    have inc (b : ℕ) : f (b+1) = f b + (A 1 i k - A 0 i k) := by
      unfold f
      have h := step i k b
      omega
    have zero (b : ℕ) : difference (xs.length+1) g b = 0 := ih (k+1) b
    change difference (xs.length+1+1) (fun b => f b * g b) a = 0
    rw [affine_mul f g _ inc,change_one (xs.length+1) g,zero,zero]
    ring

theorem psum_difference (A : ℕ → ℕ → ℕ → ℤ)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j) (n a : ℕ) :
    difference (n+1) (fun b => psum n (A b) (n^n)) a = 0 := by
  let xs := fun l => unrank n n (n^n-1-l)
  let c := fun l => if violations never [] (xs l) = 0
    then (-1 : ℤ) ^ violations below [] (xs l) else 0
  let f := fun l b => diag (A b) 0 (xs l)
  have eq : (fun b => psum n (A b) (n^n)) =
      fun b => ∑ l ∈ Finset.range (n^n), c l * f l b := by
    funext b
    unfold psum
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [c,f,xs,term,ite_mul,zero_mul]
  rw [eq,Differences.linear (n+1) (n^n) c f]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h := diag_difference A step (xs l) 0 a
  rw [show (xs l).length = n from length_unrank _ _ _] at h
  exact mul_eq_zero.mpr (Or.inr h)

end Det

namespace SampleSweep.SystemTables
open CoMoMRecursiveEvaluator CoMoMSquareSystem
variable {M r : ℕ}

private theorem entry_difference (h : ℕ) (m : Fin M → ℕ)
    (i : Unknown (Alphabet r) (Fin M)) (q : Row (Alphabet r) (Fin M)) (a : ℕ) :
    FrameSolve.entry (coefficients M r h (a+1)) m i q -
      FrameSolve.entry (coefficients M r h a) m i q =
    FrameSolve.entry (coefficients M r h 1) m i q -
      FrameSolve.entry (coefficients M r h 0) m i q := by
  rcases q with ⟨k,x⟩ | ⟨j,x⟩
  · have cancel (z u v : ℤ) : z-u-(z-v) = v-u := by ring
    simp only [FrameSolve.entry,cancel]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [coefficients,sampleEntry,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring
  · simp only [FrameSolve.entry]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [coefficients,sampleEntry,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring

/-- The degree bound uses the actual compressed order and both kinds
of equations. No invertibility hypothesis enters the difference calculation. -/
theorem baseDet_difference (r h : ℕ) (m : Fin M → ℕ) (pos : 0 < M) (a : ℕ) :
    difference (order M r + 1) (fun b => baseDet r h b m pos) a = 0 := by
  refine Det.psum_difference (fun b => extendTable (ordinaryTable r h b m pos)) ?_ (order M r) a
  intro i j b
  by_cases hi : i < order M r
  · by_cases hj : j < order M r
    · simp only [extendTable,dite_eq_left hi,dite_eq_left hj,ordinaryTable]
      exact entry_difference h m _ _ b
    · simp [extendTable,hi,hj]
  · simp [extendTable,hi]

/-- All rows through order N can be calculated from N+1 integer samples. -/
theorem baseDet_sign (r h first : ℕ) (m : Fin M → ℕ) (pos : 0 < M) (σ : ℤ)
    (head : 0 < σ * baseDet r h first m pos)
    (row : ∀ j ≤ order M r, 0 ≤ σ * difference j (fun b => baseDet r h b m pos) first)
    (t : ℕ) (ht : first ≤ t) :
    baseDet r h t m pos < 0 ↔ baseDet r h first m pos < 0 := by
  have tail : 0 < σ * baseDet r h t m pos :=
    positive_from (baseDet_difference r h m pos) head row t ht
  rcases mul_pos_iff.mp head with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases mul_pos_iff.mp tail with ⟨c,d⟩|⟨c,d⟩ <;> omega

theorem arithmeticCells_tail (w h first : ℕ) (m : Fin M → ℕ) (N : Alphabet r → ℤ)
    (pos : 0 < M) (σ : ℤ) (head : 0 < σ * baseDet r h first m pos)
    (row : ∀ j ≤ order M r, 0 ≤ σ * difference j (fun b => baseDet r h b m pos) first)
    (t : ℕ) (ht : first ≤ t) :
    arithmeticCells w h t m N = arithmeticCells w h first m N := by
  funext i left j k
  have sign := baseDet_sign r h first m pos σ head row t ht
  simp only [arithmeticCells,cramerTicks,sign]

end SampleSweep.SystemTables

namespace SampleSweep.Clock
open CoMoMRecursiveEvaluator SystemTables

theorem arithmeticFinish_tail {M r : ℕ} (w h first levels : ℕ) (m : Fin M → ℕ)
    (N : Alphabet r → ℤ) (pos : 0 < M) (σ : ℤ)
    (head : 0 < σ * baseDet r h first m pos)
    (row : ∀ j ≤ order M r, 0 ≤ σ * difference j (fun b => baseDet r h b m pos) first)
    (t : ℕ) (ht : first ≤ t) :
    arithmeticFinish w h t levels m N = arithmeticFinish w h first levels m N := by
  unfold arithmeticFinish
  rw [arithmeticCells_tail w h first m N pos σ head row t ht]

end SampleSweep.Clock
end HasseCounting.Stack
