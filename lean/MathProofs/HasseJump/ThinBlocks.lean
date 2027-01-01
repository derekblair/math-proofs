import MathProofs.HasseJump.ThinSAT

/-! # Choosing a block length without a logarithm instruction

The first b with n < b 4^b is the number of preceding capacities
at most n. Test them by repeated division so the search does not
construct enormous rejected powers.
-/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param Palette

def capacity (k : ℕ) := k * 4^k

theorem capacity_mono : Monotone capacity := fun _ _ le =>
  Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) le)

theorem le_capacity (k : ℕ) : k ≤ capacity k := by
  have one : 1 ≤ (4 : ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have h := Nat.mul_le_mul_left k one
  rwa [Nat.mul_one] at h

def bits (n : ℕ) :=
  ((List.range (n+1)).filter fun k => decide (k ≤ n/4^k)).length

theorem bits_spec (n : ℕ) :
    n < capacity (bits n) ∧ ∀ k < bits n, capacity k ≤ n := by
  have exists' : ∃ k, n < capacity k := ⟨n+1,(Nat.lt_succ_self n).trans_le (le_capacity _)⟩
  let b := Nat.find exists'
  have first : n < capacity b := Nat.find_spec exists'
  have prev (k : ℕ) (hk : k < b) : capacity k ≤ n :=
    Nat.le_of_not_gt (Nat.find_min exists' hk)
  have cuts : (Finset.range (n+1)).filter (fun k => decide (k ≤ n/4^k) = true) =
      Finset.range b := by
    ext k
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,decide_eq_true_eq,
      Nat.le_div_iff_mul_le (by positivity : 0 < 4^k)]
    constructor
    · intro hp
      by_contra! ge
      exact (first.trans_le (capacity_mono ge)).not_ge hp.2
    · intro hk
      exact ⟨Nat.lt_succ_of_le ((le_capacity k).trans (prev k hk)),prev k hk⟩
  have eq : bits n = b := by
    rw [bits,← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
      List.toFinset_filter,List.toFinset_range,cuts,Finset.card_range]
  rw [eq]
  exact ⟨first,prev⟩

theorem bits_pos (n : ℕ) : 0 < bits n := by
  have h := (bits_spec n).1
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,capacity,zero_mul] at h
  omega

theorem bits_large {n k : ℕ} (h : capacity k ≤ n) : k < bits n := by
  by_contra! le
  exact (bits_spec n).1.not_ge ((capacity_mono le).trans h)

theorem capacity_bound (n : ℕ) : capacity (bits n) ≤ 8*(n+1) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (bits_pos n).ne'
  have prev := (bits_spec n).2 k (by omega)
  rw [eq,capacity,pow_succ]
  rw [capacity] at prev
  by_cases h : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have one : 4^k ≤ k*4^k := by
      simpa only [one_mul] using Nat.mul_le_mul_right (4^k) (show 1 ≤ k by omega)
    nlinarith only [one,prev]

def groups (n : ℕ) := 4^bits n

theorem groups_bound (n : ℕ) : groups n ≤ 8*(n+1) := by
  have h := Nat.mul_le_mul_right (groups n) (show 1 ≤ bits n from bits_pos n)
  rw [one_mul] at h
  exact h.trans (capacity_bound n)

def width (n : ℕ) := 3*groups n

def letters (n : ℕ) := alphabet (bits n)

def matrix (x : Formula) := tests x (bits x.1) (groups x.1) (letters x.1)

def calls (n : ℕ) := (width n + 1)^letters n

def batch (x : Formula) := (List.range (calls x.1)).map (job (width x.1) (letters x.1) (matrix x))

theorem batch_correct (x : Formula) :
    ((batch x).map Grid.answer).any id = answer x := by
  apply Bool.eq_iff_iff.mpr
  have room : x.1 ≤ groups x.1 * bits x.1 := by
    rw [Nat.mul_comm]
    exact (bits_spec x.1).1.le
  rw [answer_true,reduce (bits_pos x.1) room]
  simp only [batch,List.any_eq_true,List.mem_map,List.mem_range,id_eq]
  constructor
  · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,ok⟩
    exact ⟨z,hz,ok⟩
  · rintro ⟨z,hz,ok⟩
    exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,ok⟩

end HasseJump.Thin.SAT
