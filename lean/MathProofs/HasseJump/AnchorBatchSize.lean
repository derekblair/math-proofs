import MathProofs.HasseJump.AnchorBatch

/-! # The batch code for a named family and its individual calls -/

namespace HasseJump.AnchorOrder.Family
open HasseTreedepth Param

variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (k D T : ℕ)

def packet : Batch := (k,D,K,T,(List.finRange m).map fun j => F.row (r.symm j))

theorem packet_length : (Batch.calls (F.packet r k D T)).length = k :=
  Batch.length_calls _

theorem packet_at (i : Fin k) :
    (Batch.calls (F.packet r k D T)).get
      ⟨i.val,by rw [packet_length]; exact i.isLt⟩ =
      (selected k D i,F.lifted r (selected k D i) T) :=
  Batch.get_calls (F.packet r k D T) i

theorem upper_le (e : E) : F.upper e ≤ K := by
  unfold upper
  cases F.dst e with
  | none => exact le_rfl
  | some j => exact j.isLt.le

theorem packet_size [Fintype E] (hk : k ≤ D) (hK : K ≤ D) (ht : T ≤ D)
    (pos : ∀ e, 0 < F.d e) (total : ∑ e, F.d e ≤ D) :
    csize (F.packet r k D T) ≤ D * (3*D+6) + 4*D + 9 := by
  classical
  have count : m ≤ D := by
    have le : ∑ _e : E, 1 ≤ ∑ e, F.d e :=
      Finset.sum_le_sum fun e _ => pos e
    simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      Fintype.card_congr r,Fintype.card_fin] using le.trans total
  let rows := (List.finRange m).map fun j => F.row (r.symm j)
  have len : rows.length = m := by simp [rows]
  have entry : ∀ x ∈ rows, csize x ≤ 3*D+5 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    have d : F.d (r.symm j) ≤ D :=
      (Finset.single_le_sum (f := F.d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans total
    have a := (F.src (r.symm j)).isLt
    have b := F.upper_le (r.symm j)
    simp only [row,csize_prod,csize_nat]
    omega
  have small := sum_map_le_of_mem entry
  rw [len] at small
  have bound := Nat.mul_le_mul_right (3*D+5) count
  change csize (k,D,K,T,rows) ≤ _
  simp only [csize_prod,csize_nat,csize_list,len]
  rw [Nat.mul_add D (3*D) 6]
  rw [Nat.mul_add m (3*D) 5,Nat.mul_add D (3*D) 5] at bound
  rw [Nat.mul_add m (3*D) 5] at small
  omega

end HasseJump.AnchorOrder.Family
