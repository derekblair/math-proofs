import MathProofs.DyadicRank.StoredBodyMembers
import MathProofs.DyadicRank.StoredBodyLoad

/-! Count the payload behind the descending query, including the
possibility of no updates at a requested address. -/
namespace DyadicRank.StoredBody
open StoredBit StoredLift
variable {p n q : ℕ} (u : List ℕ)

def volume (n : ℕ) (u : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => volume n u k + (StoredLift.factors n u k).length

theorem row_volume (r : ℕ) :
    volume n u (r*(2*n)) = (∑ i ∈ Finset.range r, (members u i).length)*n := by
  induction r with
  | zero => simp [volume]
  | succ r ih =>
    have step (j : ℕ) (hj : j ≤ 2*n) :
        volume n u (r*(2*n)+j) =
          volume n u (r*(2*n)) + (members u r).length * min j n := by
      induction j with
      | zero => simp
      | succ j hi =>
        obtain ⟨hd,hm⟩ := split_index r hj
        unfold index at hd hm
        rw [Nat.add_succ,volume,hi (by omega),StoredLift.factors,hd,hm]
        by_cases hl : j < n
        · rw [ite_eq_left hl,List.length_map,min_eq_left hl.le,min_eq_left hl,Nat.mul_succ,
            Nat.add_assoc]
        · rw [ite_eq_right hl,min_eq_right (by omega),min_eq_right (by omega)]
          rfl
    rw [Nat.succ_mul,step _ le_rfl,min_eq_right (by omega),ih,
      Finset.sum_range_succ,Nat.add_mul]

theorem distribute_length (v : Weight q) (g : ℕ → ZMod q) (r : ℕ) :
    (distribute n u v (query n r) ((query n r).map g)).length = volume n u r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [query,volume]
    split
    · rw [List.map_cons,distribute,List.length_append,scatter_size,ih,
        show (address r - 1)/2 = r by unfold address; omega,Nat.add_comm]
    · rename_i h
      simp only [ih,StoredLift.factors,h,ite_false,List.length_nil,Nat.add_zero]

theorem word_length (hu : u ∈ partitions p) (v : Weight q) (g : ℕ → ZMod q) :
    let js := query n ((p+2)*(2*n))
    (distribute n u v js (js.map g)).length = (p+2)*n := by
  dsimp only
  rw [distribute_length,row_volume,member_sum hu]

end DyadicRank.StoredBody
