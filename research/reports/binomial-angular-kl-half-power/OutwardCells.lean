import Mathlib
import ArcMesh
import OutwardWeight

namespace BinomialAngularKL
open Set Real MeasureTheory

noncomputable def angularGrid (n k : ℕ) : ℝ := angle ((k : ℝ)/n)

def outwardLo (n k : ℕ) : ℕ := if 2*k ≤ n then k-1 else k
def outwardHi (n k : ℕ) : ℕ := if 2*k ≤ n then k else k+1

noncomputable def outwardCell (n k : ℕ) : Set ℝ :=
  Ioc (angularGrid n (outwardLo n k)) (angularGrid n (outwardHi n k))

noncomputable def angularMesh (n : ℕ) : ℝ :=
  π / (2 * √(2:ℝ) * √(n:ℝ))

theorem angle_mono : Monotone angle := fun _ _ h =>
  arcsin_le_arcsin (sqrt_le_sqrt h)

theorem angularGrid_mono (n : ℕ) : Monotone (angularGrid n) := by
  intro i j hij
  apply angle_mono
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem outwardCell_measurable (n k : ℕ) : MeasurableSet (outwardCell n k) := measurableSet_Ioc

theorem outwardCell_finite (n k : ℕ) : volume (outwardCell n k) ≠ ⊤ :=
  measure_Ioc_lt_top.ne

theorem angularGrid_nonneg (n k : ℕ) : 0 ≤ angularGrid n k :=
  arcsin_nonneg.2 (sqrt_nonneg _)

theorem angularGrid_le_half_pi (n k : ℕ) : angularGrid n k ≤ π/2 :=
  arcsin_le_pi_div_two _

theorem outwardCell_subset (n k : ℕ) : outwardCell n k ⊆ Icc (0:ℝ) (π/2) := by
  intro x hx
  exact ⟨(angularGrid_nonneg n _).trans hx.1.le, hx.2.trans (angularGrid_le_half_pi n _)⟩

theorem outwardCell_disjoint {n i j : ℕ} (hij : i < j) :
    Disjoint (outwardCell n i) (outwardCell n j) := by
  have h : outwardHi n i ≤ outwardLo n j := by
    unfold outwardHi outwardLo
    split_ifs <;> omega
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact (not_lt_of_ge (hi.2.trans (angularGrid_mono n h))) hj.1

theorem outwardCell_pairwise (n : ℕ) :
    Pairwise (fun i j => Disjoint (outwardCell n i) (outwardCell n j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact outwardCell_disjoint h
  · exact (outwardCell_disjoint h).symm

private theorem q_left_iff {n k : ℕ} (hn : 0 < n) :
    ((k:ℝ)/n ≤ 1/2) ↔ 2*k ≤ n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hp]
  constructor
  · intro h
    exact_mod_cast (show (2:ℝ)*k ≤ n by linarith)
  · intro h
    have h' : (2:ℝ)*k ≤ n := by exact_mod_cast h
    linarith

private theorem grid_prev {n k : ℕ} (hk : 0 < k) :
    angularGrid n (k-1) = angle ((k:ℝ)/n-1/n) := by
  unfold angularGrid
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_div]

private theorem grid_next (n k : ℕ) :
    angularGrid n (k+1) = angle ((k:ℝ)/n+1/n) := by
  unfold angularGrid
  congr 1
  push_cast
  exact add_div _ _ _

private theorem mesh_from_angle {n : ℕ} (hn : 2 ≤ n) :
    angle (1/(n:ℝ)) ≤ angularMesh n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : √(1/(n:ℝ)) ≤ √(2:ℝ)/2 := by
    apply (sqrt_le_left (by positivity)).2
    have hd : (1:ℝ)/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn'
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold angle angularMesh
  refine (arcsin_small_chord (sqrt_nonneg _) hs).trans_eq ?_
  rw [sqrt_div (by norm_num : (0:ℝ) ≤ 1), sqrt_one]
  ring

/-- Width of every interior outward cell, with the exact mesh constant. -/
theorem outwardCell_width {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    angularGrid n (outwardHi n k)-angularGrid n (outwardLo n k) ≤ angularMesh n := by
  have hn : 2 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : (0:ℝ) ≤ 1/n := by positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : ((k:ℝ)+1) ≤ n := by exact_mod_cast hkn
  apply le_trans _ (mesh_from_angle hn)
  unfold outwardHi outwardLo
  split_ifs with h
  · rw [grid_prev hk]
    change angle ((k:ℝ)/n)-angle ((k:ℝ)/n-1/n) ≤ angle (1/(n:ℝ))
    have hleft := (q_left_iff (by omega : 0 < n)).2 h
    have hu : 0 ≤ (k:ℝ)/n-1/n := sub_nonneg.mpr (div_le_div_of_nonneg_right hk' hn'.le)
    have hh := left_mesh_width hu hp (show (k:ℝ)/n-1/n+1/n ≤ 1/2 by linarith)
    simpa only [sub_add_cancel] using hh
  · rw [grid_next]
    change angle ((k:ℝ)/n+1/n)-angle ((k:ℝ)/n) ≤ angle (1/(n:ℝ))
    have hright : 1/2 ≤ (k:ℝ)/n := le_of_lt (lt_of_not_ge
      (fun hh => h ((q_left_iff (by omega : 0<n)).1 hh)))
    apply right_mesh_width hright hp
    rw [← add_div]
    exact (div_le_one hn').2 hkn'

theorem outwardCell_center_proximity {n k : ℕ} (hk : 0 < k) (hkn : k < n) {t : ℝ}
    (ht : t ∈ outwardCell n k) :
    |t-angularGrid n k| ≤ angularMesh n := by
  apply le_trans _ (outwardCell_width hk hkn)
  have h₀ : angularGrid n (outwardLo n k) ≤ angularGrid n k := by
    apply angularGrid_mono
    unfold outwardLo
    split_ifs <;> omega
  have h₁ : angularGrid n k ≤ angularGrid n (outwardHi n k) := by
    apply angularGrid_mono
    unfold outwardHi
    split_ifs <;> omega
  have h₂ := ht.1
  have h₃ := ht.2
  change angularGrid n (outwardLo n k) < t at h₂
  change t ≤ angularGrid n (outwardHi n k) at h₃
  apply abs_le.2
  constructor <;> linarith

theorem outwardCell_volume {n k : ℕ} :
    volume.real (outwardCell n k) =
      angularGrid n (outwardHi n k)-angularGrid n (outwardLo n k) := by
  have h : outwardLo n k ≤ outwardHi n k := by
    unfold outwardLo outwardHi
    split_ifs <;> omega
  simp [outwardCell, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (angularGrid_mono n h))]

theorem outwardCell_weight {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (n.choose k : ℝ) * ((k:ℝ)/n)^k * (((n-k:ℕ):ℝ)/n)^(n-k) ≤
      √(2*(n:ℝ)/π) * volume.real (outwardCell n k) := by
  have hs : k+(n-k)=n := by omega
  have H := binomial_outward_weight k (n-k) hk (by omega)
  dsimp only at H
  rw [hs] at H
  rw [outwardCell_volume]
  unfold outwardHi outwardLo
  split_ifs with h
  · rw [grid_prev hk]
    rw [ite_eq_left ((q_left_iff (by omega : 0<n)).2 h)] at H
    exact H
  · rw [grid_next]
    rw [ite_eq_right (fun x => h ((q_left_iff (by omega : 0<n)).1 x))] at H
    exact H

#print axioms outwardCell_pairwise
#print axioms outwardCell_width
#print axioms outwardCell_center_proximity
#print axioms outwardCell_weight
end BinomialAngularKL
