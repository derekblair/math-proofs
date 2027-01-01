import MathProofs.DyadicRank.StoredHeadMerge

/-! Both the number of stored words and the number of poll slots
fit a common allowance, even if the active set is empty. -/
noncomputable section
namespace DyadicRank.StoredHead
open Finset
open StoredPivot (order active hits scanFee)
open StoredStream (sorted)
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

def slots (R : I → Finset (Fin n)) := ((active R).card+1)*Fintype.card I

theorem cells_eq (R : I → Finset (Fin n)) :
    cells (sorted R) (order I) = Sparse.mass R univ + Fintype.card I := by
  rw [cells,← List.sum_toFinset _ (show (order I).Nodup from sort_nodup _ _),
    StoredPivot.ordered]
  simp only [line,sorted,List.length_append,List.length_map,length_sort,
    List.length_cons,List.length_nil,Nat.zero_add,sum_add_distrib,sum_const,
    card_univ,Nat.nsmul_eq_mul,Nat.mul_one,Sparse.mass]

theorem cells_le (R : I → Finset (Fin n)) :
    cells (sorted R) (order I) ≤ slots R := by
  have h : Sparse.mass R univ ≤ ∑ _i : I, (active R).card := by
    refine sum_le_sum fun i _ => card_le_card ?_
    exact fun j hj => mem_biUnion.mpr ⟨i,mem_univ _,hj⟩
  rw [sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  rw [cells_eq,slots,Nat.succ_mul]
  exact Nat.add_le_add_right h _

theorem slots_le (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) :
    slots R ≤ scanFee (ZMod q) R := by
  let d := Fintype.card I
  have he : (active R).card*d ≤ ∑ j ∈ active R, (2*d+d*(hits R j).card) := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => (show d ≤ 2*d by omega).trans (Nat.le_add_right _ _)
  have hd : d ≤ d^2 := Nat.le_self_pow (by decide) _
  rw [slots,Nat.succ_mul,Nat.add_comm]
  exact (Nat.add_le_add hd he).trans (Nat.le_add_right _ _)

end DyadicRank.StoredHead
