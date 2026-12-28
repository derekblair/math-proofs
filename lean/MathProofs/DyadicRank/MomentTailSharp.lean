import MathProofs.DyadicRank.MomentTailMaximum

/-! Sharpness for the walk criterion alone. A failed criterion does
not imply a lower bound on the cost of computing the profile. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
open MomentGrid (rankScale)
variable {n : ℕ}

def complete (n : ℕ) : Input n := fun x => (univ.erase x).toList

theorem complete_loopless (x : Fin n) : x ∉ complete n x := by
  simp [complete]

theorem complete_counts (n : ℕ) :
    Arena.entries (complete n) = n*(n-1) ∧ walks (complete n) = n*(n-1)^2 := by
  have hd (x : Fin n) : ((complete n) x).toFinset.card = n-1 := by
    rw [complete,toList_toFinset,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
  have ha : arcCount (complete n) = n*(n-1) := by
    simp only [arcCount,hd,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  constructor
  · have he (x : Fin n) : (complete n x).length = n-1 := by
      rw [complete,length_toList,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
    simp only [Arena.entries,he,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  · change (∑ x, (pinDegrees (complete n)).inCount x * ((complete n) x).toFinset.card) = _
    simp only [hd]
    rw [← Finset.sum_mul,arcCount_in,ha,sq,Nat.mul_assoc]

theorem complete_overrun (n r p : ℕ) :
    overrun (complete n) r p = n*((n-1)^2 - (2*(n-1)*r + rankScale r p)) := by
  have he (d : ℕ) : n*d^2 - (2*(n*d)*r + n*rankScale r p) =
      n*(d^2 - (2*d*r + rankScale r p)) := by
    rw [Nat.mul_sub,show 2*(n*d)*r + n*rankScale r p = n*(2*d*r + rankScale r p) by ring]
  obtain ⟨ha,hw⟩ := complete_counts n
  rw [overrun,window,ha,hw]
  exact he (n-1)

theorem window_all_iff (n r p : ℕ) :
    (∀ N : Input n, (∀ x, x ∉ N x) → walks N ≤ window n (Arena.entries N) r p) ↔
      (n-1)^2 ≤ 2*(n-1)*r + rankScale r p := by
  constructor
  · intro h
    have hz := (overrun_iff (complete n) r p).mpr (h (complete n) complete_loopless)
    rw [complete_overrun] at hz
    by_cases hn : n = 0
    · subst n
      simp
    have ht := (mul_eq_zero.mp hz).resolve_left hn
    omega
  · intro h N hn
    have he := overrun_order N hn r p
    rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero] at he
    exact (overrun_iff N r p).mp (Nat.eq_zero_of_le_zero he)

end DyadicRank.MomentTail
