import MathProofs.Erdos151.RamseyWindow94

/-! On 26 vertices with 77 edges the adjusted minimum cannot be
attained only at sevens when it is 94. A seven attaining 94 has a
neighbor of degree other than four or seven, by reduction modulo three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Window94

private theorem rate {d c : ℕ} (hi : d ≤ 7) (row : 154 ≤ 2*c + 2*(d*7))
    (lo : 94 + 10*d ≤ 2*c + 2*(d*d))
    (only : 94 + 10*d = 2*c + 2*(d*d) → d = 7) :
    2*(if d ≠ 4 ∧ d ≠ 7 then d else 0) + (1480 + 140*d) ≤ 15*(2*c + 2*(d*d)) := by
  interval_cases d <;> simp at * <;> omega

variable {U : Type} [Fintype U] {A : SimpleGraph U} {S : Finset U}

set_option maxHeartbeats 1600000 in
theorem nonseven (h : Thin A S 7) (n : S.card = 26) (m : mass A S = 154)
    (lo : ∀ v ∈ S, 94 + 10*(neighborsIn A S v).card ≤ score A S v) :
    ∃ v ∈ S, 94 + 10*(neighborsIn A S v).card = score A S v ∧
      (neighborsIn A S v).card ≠ 7 := by
  by_contra! only
  let d := fun v => (neighborsIn A S v).card
  let T := S.filter fun v => d v ≠ 4 ∧ d v ≠ 7
  have total : ∑ v ∈ S, score A S v = 4004 := by
    have eq := sum_congr (s₁ := S) rfl (fun _ i => h.mass_split i)
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m,rowsum_total] at eq
    unfold score
    rw [sum_add_distrib,← mul_sum]
    exact eq
  have degrees : ∑ v ∈ S, d v = 154 := m
  have upper (v) (i : v ∈ S) :
      2*(if d v ≠ 4 ∧ d v ≠ 7 then d v else 0) + (1480 + 140*d v) ≤
        15*score A S v := by
    obtain ⟨c,e⟩ := mass_even A (dual A S v)
    have f : score A S v = 2*c + 2*(d v*d v) := by rw [score,e]
    have a := h.mass_split i
    have b := h.rowsum_le v
    change rowsum A S v ≤ d v * 7 at b
    have l := lo v i
    have o := only v i
    rw [f] at l o ⊢
    exact rate (h.deg i) (by omega) l o
  have cap : 2*links A T S ≤ 20 := by
    have b := sum_le_sum upper
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
      n,← mul_sum,degrees,← mul_sum,total] at b
    change 2*(∑ v ∈ T, d v) ≤ 20
    unfold T
    omega
  have lower (v) (i : v ∈ S) :
      96 + 10*d v ≤ score A S v + 2*(neighborsIn A T v).card := by
    have l : 94 + 10*d v ≤ score A S v := lo v i
    obtain ⟨c,e⟩ := mass_even A (dual A S v)
    have f : score A S v = 2*c + 2*(d v*d v) := by rw [score,e]
    by_contra! bad
    have eq : 94 + 10*d v = score A S v := by omega
    have seven : d v = 7 := only v i eq
    have no : (neighborsIn A T v).card = 0 := by omega
    have side (w) (j : w ∈ neighborsIn A S v) :
        d w + 3*(if d w = 4 then 1 else 0) = 7 := by
      obtain ⟨k,g⟩ := mem_neighbors.mp j
      by_cases a : d w = 4
      · simp [a]
      have b : d w = 7 := by
        by_contra ne
        exact (card_pos.mpr (show (neighborsIn A T v).Nonempty from
          ⟨w,mem_neighbors.mpr ⟨mem_filter.mpr ⟨k,a,ne⟩,g⟩⟩)).ne' no
      simp [b]
    have t := sum_congr (s₁ := neighborsIn A S v) rfl side
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at t
    have r : 2*c + 2*(∑ w ∈ neighborsIn A S v, d w) = 154 := by
      have z := h.mass_split i
      rw [e,m] at z
      exact z
    rw [seven] at f eq
    change (neighborsIn A S v).card = 7 at seven
    rw [seven] at t
    omega
  have b := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,n,← mul_sum,degrees,total,
    ← mul_sum] at b
  rw [links_flip] at cap
  unfold links at cap
  omega

end Erdos151.Quiet111
