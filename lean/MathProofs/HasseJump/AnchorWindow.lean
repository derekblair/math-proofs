import MathProofs.HasseJump.AnchorPrimes
import MathProofs.HasseTreedepth.Primes

/-! # A polynomial search interval for the same first k primes

If the interval contains fewer than k primes, their product is small
enough for the nondividing-prime theorem of PR #191. The prime it
produces belongs to the interval, a contradiction.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Finset

def ceiling (k D : ℕ) := HasseTreedepth.cutoff (D + 24*k)

theorem ceiling_pow (k D : ℕ) :
    ceiling k D ^ k ≤ (D+24*k).factorial * 2^(D+24*k) := by
  let m := D + 20*k
  have a : 32 * (D+24*k+1) ≤ 2^6 * (m+1) := by
    change _ ≤ 64 * (m+1)
    unfold m
    omega
  have b : (m+1)^(4*k) ≤ (D+24*k).factorial := by
    calc
      _ ≤ m.factorial * (m+1)^(4*k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (m+4*k).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by rw [show m+4*k = D+24*k by unfold m; omega]
  unfold ceiling HasseTreedepth.cutoff
  rw [← pow_mul]
  refine (Nat.pow_le_pow_left a (4*k)).trans ?_
  rw [mul_pow,← pow_mul, Nat.mul_comm (2^(6*(4*k)))]
  exact Nat.mul_le_mul b (Nat.pow_le_pow_right (by decide) (by omega))

theorem ceiling_length (k D : ℕ) : k ≤ (scan D (ceiling k D)).length := by
  let S := (scan D (ceiling k D)).toFinset
  have mem (p : ℕ) : p ∈ S ↔ p.Prime ∧ D < p ∧ p ≤ ceiling k D :=
    List.mem_toFinset.trans (mem_scan _ _ _)
  by_contra h
  have few : S.card ≤ k := by
    rw [show S.card = (scan D (ceiling k D)).length from
      List.toFinset_card_of_nodup (scan_nodup _ _)]
    omega
  have pos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => ((mem p).mp hp).1.pos
  have bound : (∏ p ∈ S, p) ≤ ceiling k D ^ k := by
    calc
      _ ≤ ∏ _p ∈ S, ceiling k D := prod_le_prod (s := S) fun p hp => ((mem p).mp hp).2.2
      _ = ceiling k D ^ S.card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (by unfold ceiling HasseTreedepth.cutoff; positivity) few
  obtain ⟨p,hp,lo,hi,miss⟩ := exists_prime_not_dvd (D+24*k) _ pos
    (bound.trans (ceiling_pow k D))
  exact miss (dvd_prod_of_mem (fun p => p) ((mem p).mpr ⟨hp,by omega,hi⟩))

private theorem scan_prefix {D a b i : ℕ} (le : a ≤ b) (hi : i < (scan D a).length) :
    (scan D b).getD i 0 = (scan D a).getD i 0 := by
  unfold scan
  rw [show b+1 = (a+1)+(b-a) by omega,List.range_add,List.filter_append]
  exact HasseTreedepth.List.getD_append_left' 0 hi

theorem selected_ceiling {k D : ℕ} (pos : 0 < D) (i : Fin k) :
    selected k D i = (scan D (ceiling k D)).getD i.val 0 := by
  rcases le_total (ceiling k D) (2^k*D) with le | le
  · exact scan_prefix le (lt_of_lt_of_le i.isLt (ceiling_length k D))
  · exact (scan_prefix le (lt_of_lt_of_le i.isLt (scan_length k pos))).symm

theorem selected_le_ceiling {k D : ℕ} (pos : 0 < D) (i : Fin k) :
    selected k D i ≤ ceiling k D := by
  rw [selected_ceiling pos i]
  have hi := lt_of_lt_of_le i.isLt (ceiling_length k D)
  rw [List.getD_eq_getElem _ _ hi]
  exact ((mem_scan _ _ _).mp (List.getElem_mem hi)).2.2

end HasseJump.AnchorOrder
