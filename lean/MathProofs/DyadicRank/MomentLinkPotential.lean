import MathProofs.DyadicRank.MomentLink

/-! At each vertex take the binary length of the size of its
bucket. Every name write raises this potential by at least one.
The potential is used only for the estimate. -/
namespace DyadicRank.MomentLink
open Batch (bits bits_mono bits_le lt_two_pow)
open Finset
variable {n : ℕ} {t : Book n} {i j : Fin n}

theorem size_le (ht : Good t) (i : Fin n) : t.size i ≤ n := by
  rw [← ht.length i,← List.toFinset_card_of_nodup (ht.distinct i)]
  exact (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem size_sum (ht : Good t) (i : Fin n) :
    t.size i = ∑ x, if t.tag x = i then 1 else 0 := by
  have he : (univ.filter fun x => t.tag x = i) = (t.bucket i).toFinset := by
    ext x
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset,ht.mem]
  rw [← sum_filter,he,sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
    List.toFinset_card_of_nodup (ht.distinct i),ht.length]

theorem total_size (ht : Good t) : (∑ i, t.size i) = n := by
  simp_rw [size_sum ht]
  rw [sum_comm]
  simp

theorem doubles {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    bits a + 1 ≤ bits (a+b) := by
  have hu := lt_two_pow (a+b)
  cases hk : bits (a+b) with
  | zero => rw [hk,pow_zero] at hu; omega
  | succ k =>
    rw [hk,pow_succ] at hu
    exact Nat.succ_le_succ (bits_le (by omega))

def potential (t : Book n) := ∑ x, bits (t.size (t.tag x))

theorem fund (ht : Good t) : potential t ≤ n*bits n := by
  calc
    _ ≤ ∑ _x : Fin n, bits n := sum_le_sum fun x _ => bits_mono (size_le ht (t.tag x))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem initial (n : ℕ) : potential (start n) = n := by
  simp only [potential,start,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    show bits 1 = 1 by decide,Nat.mul_one]

theorem gain (ht : Good t) (hs : t.size i ≤ t.size j) (x : Fin n) :
    bits (t.size (t.tag x)) + (if t.tag x = i then 1 else 0) ≤
      bits ((splice t i j).1.size ((splice t i j).1.tag x)) := by
  rw [splice_tag ht]
  by_cases hi : t.tag x = i
  · have hp : 0 < t.size i := by
      rw [← ht.length i]
      exact List.length_pos_of_mem ((ht.mem i x).mpr hi)
    rw [ite_eq_left hi,ite_eq_left hi,hi]
    simp only [splice,Function.update_self]
    exact doubles hp hs
  · rw [ite_eq_right hi,ite_eq_right hi,Nat.add_zero]
    by_cases hj : t.tag x = j
    · rw [hj]
      simp only [splice,Function.update_self]
      exact bits_mono (Nat.le_add_left _ _)
    · simp only [splice,Function.update_of_ne hj,Function.update_of_ne hi,le_refl]

theorem splice_paid (ht : Good t) (hs : t.size i ≤ t.size j) :
    potential t + (splice t i j).2 ≤ potential (splice t i j).1 := by
  rw [splice_moves ht,size_sum ht i,potential,← sum_add_distrib]
  exact sum_le_sum fun x _ => gain ht hs x

end DyadicRank.MomentLink
