import HasseColumnIndex

/-! Number equations by their offset, then by station or inactive
coordinate. Only the offsets of degree strictly below M occur. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction

def splitRow (M r : ℕ) :
    Row (Alphabet r) (Fin M) ≃
      OffsetBelow (Alphabet r) (Fintype.card (Fin M)) × (Fin M ⊕ Alphabet r) where
  toFun := fun
    | .inl (k,x) => (x,.inl k)
    | .inr (j,x) => (x,.inr j)
  invFun := fun
    | (x,.inl k) => .inl (k,x)
    | (x,.inr j) => .inr (j,x)
  left_inv := by rintro (⟨k,x⟩|⟨j,x⟩) <;> rfl
  right_inv := by rintro ⟨x,t⟩; cases t <;> rfl

def rowTag (M r : ℕ) : (Fin M ⊕ Alphabet r) ≃ Fin (M+r) :=
  (Equiv.sumCongr (Equiv.refl _) (Exec.number r)).trans finSumFinEquiv

private theorem below_iff {M r : ℕ} (pos : 0 < M) (x : Alphabet r → ℕ) :
    deg x < Fintype.card (Fin M) ↔ deg x ≤ M-1 := by
  rw [Fintype.card_fin]
  omega

def rowBlocks (M r : ℕ) (pos : 0 < M) :
    OffsetBelow (Alphabet r) (Fintype.card (Fin M)) ≃ Fin (blocks (M-1) r).length :=
  (Equiv.subtypeEquivRight (below_iff (r := r) pos)).trans (blockIndex (M-1) r (M-1) rfl)

def rowAddress (M r : ℕ) (pos : 0 < M) :
    Row (Alphabet r) (Fin M) ≃ Fin ((blocks (M-1) r).length * (M+r)) :=
  (splitRow M r).trans ((Equiv.prodCongr (rowBlocks M r pos) (rowTag M r)).trans finProdFinEquiv)

theorem rowOrder (M r : ℕ) (pos : 0 < M) :
    (blocks (M-1) r).length * (M+r) = order M r := by
  have e := Fintype.card_congr ((rowAddress M r pos).symm.trans
    ((squareIndexEquiv (Alphabet r) (Fin M)).symm.trans (columnIndex M r)))
  rwa [Fintype.card_fin,Fintype.card_fin] at e

def rowIndex (M r : ℕ) (pos : 0 < M) :
    Row (Alphabet r) (Fin M) ≃ Fin (order M r) :=
  (rowAddress M r pos).trans (finCongr (rowOrder M r pos))

theorem rowIndex_val {M r : ℕ} (pos : 0 < M) (x : Row (Alphabet r) (Fin M)) :
    (rowIndex M r pos x).val =
      (blocks (M-1) r).idxOf (splitRow M r x).1.val * (M+r) +
        (rowTag M r (splitRow M r x).2).val := by
  change (rowTag M r (splitRow M r x).2).val +
    (M+r) * (blocks (M-1) r).idxOf (splitRow M r x).1.val = _
  ac_rfl

end HasseCounting.Stack.SampleSweep.SystemTables
