
namespace AgrawalIV1

/-- Each finite row can be checked on exactly its legal intensity-index range. -/
def BlockIntegerOK (i : ℕ) : Prop :=
  ∀ j : Fin (Nat.sqrt (intensityCap i-1)+1), ∀ r : Fin 46,
    rowFastNumerator (blockHi i) (r.val+10) (fastCellMass i) (cellDev i (j.val+1)) ≤
      targetNumerator (r.val+10)

instance (i : ℕ) : Decidable (BlockIntegerOK i) := by unfold BlockIntegerOK; infer_instance

theorem computedGuard_of_all_blocks (h : ∀ i : Fin 210, BlockIntegerOK i.val) :
    FastComputedCensusGuard := by
  intro i hi j hj _ hcap r hr hr₁
  have hJ : j-1 ≤ Nat.sqrt (intensityCap i-1) := by
    apply Nat.le_sqrt.2
    rw [← pow_two]
    omega
  have hR : r-10 < 46 := by omega
  let jj : Fin (Nat.sqrt (intensityCap i-1)+1) := ⟨j-1,by omega⟩
  let rr : Fin 46 := ⟨r-10,hR⟩
  have hh := h ⟨i,hi⟩ jj rr
  change rowFastNumerator (blockHi i) ((r-10)+10) (fastCellMass i)
      (cellDev i ((j-1)+1)) ≤ targetNumerator ((r-10)+10) at hh
  rwa [Nat.sub_add_cancel hr,Nat.sub_add_cancel (by omega : 1≤j)] at hh

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem firstFourBlocks : ∀ i : Fin 4, BlockIntegerOK i.val := by
  decide +kernel

#print axioms computedGuard_of_all_blocks
#print axioms firstFourBlocks
end AgrawalIV1
