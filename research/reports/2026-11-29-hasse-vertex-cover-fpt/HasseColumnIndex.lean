import HasseSystemCount

/-! Use exactly the layout of the old coefficient bank for the columns
of both Cramer tables. The slot varies fastest within a block. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction

def blocks (M r : ℕ) := bankOrder M r ((M+1)^r)

def order (M r : ℕ) := (blocks M r).length * M

theorem blocks_mem {M r : ℕ} {x : Alphabet r → ℕ} :
    x ∈ blocks M r ↔ deg x ≤ M := bankComplete

def blockIndex (M r cap : ℕ) (size : cap = M) :
    OffsetLE (Alphabet r) cap ≃ Fin (blocks M r).length where
  toFun x := ⟨(blocks M r).idxOf x.val,
    List.idxOf_lt_length_iff.mpr (blocks_mem.mpr (x.property.trans size.le))⟩
  invFun i := ⟨(blocks M r)[i.val],
    (blocks_mem.mp (List.getElem_mem i.isLt)).trans size.ge⟩
  left_inv x := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr
      (blocks_mem.mpr (x.property.trans size.le)))
  right_inv i := by
    apply Fin.ext
    have unique : (blocks M r).Nodup := bankUnique _ le_rfl
    exact unique.idxOf_getElem i i.isLt

def columnIndex (M r : ℕ) :
    Unknown (Alphabet r) (Fin M) ≃ Fin (order M r) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodCongr
    (blockIndex M r _ (Fintype.card_fin M)) (Equiv.refl (Fin M))).trans finProdFinEquiv)

theorem columnIndex_val {M r : ℕ} (x : Unknown (Alphabet r) (Fin M)) :
    (columnIndex M r x).val = (blocks M r).idxOf x.2.val * M + x.1.val := by
  change x.1.val + M * (blocks M r).idxOf x.2.val = _
  ac_rfl

theorem column_test {M r : ℕ} (p : Fin (order M r)) (x : Unknown (Alphabet r) (Fin M)) :
    p.val = (blocks M r).idxOf x.2.val * M + x.1.val ↔ (columnIndex M r).symm p = x := by
  rw [← columnIndex_val x]
  constructor
  · intro e
    rw [show p = columnIndex M r x from Fin.ext e,Equiv.symm_apply_apply]
  · intro e
    rw [← e,Equiv.apply_symm_apply]

end HasseCounting.Stack.SampleSweep.SystemTables
