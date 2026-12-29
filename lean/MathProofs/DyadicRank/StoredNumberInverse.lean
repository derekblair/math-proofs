import MathProofs.DyadicRank.StoredNumberCut

/-! The finite equivalence in the old interpreter is arbitrary.
Rename its semantic identifiers by a permutation. No implementation
of that permutation is needed for computing a physical address. -/
noncomputable section
namespace DyadicRank.StoredNumber
open StoredBias (locate locate_fee indexCost)
open Tape.Ram (address address_val resolve resolve_address)
variable {n p k : ℕ}

def backFee (n p k : ℕ) := width n p k+width n p k+1+indexCost n p

def back (j : Addr n p k) : Reg n p k × ℕ :=
  if h : (cut j).1 < 2^width n p k then
    let r := locate (⟨j.val,(test j).mp h⟩ : Fin ((2+p)*n))
    (.inl r.1,(cut j).2+r.2)
  else (.inr ⟨(cut j).1 % 2^width n p k,offset_lt j h⟩,(cut j).2+indexCost n p)

theorem back_eq (j : Addr n p k) : back j = (unplace j,backFee n p k) := by
  by_cases h : (cut j).1 < 2^width n p k
  · simp only [back,unplace,dite_eq_left h,dite_eq_left ((test j).mp h),
      locate_fee,(cut_eq j).2,backFee]
  · have hn := mt (test j).mpr h
    simp only [back,unplace,dite_eq_right h,dite_eq_right hn,(cut_eq j).2,backFee]
    <;> exact Prod.ext (congrArg Sum.inr (Fin.ext (low j h))) rfl

def perm (n p k : ℕ) : Reg n p k ≃ Reg n p k :=
  (layout n p k).trans (Fintype.equivFin (Reg n p k)).symm

theorem at_perm (i : Reg n p k) :
    Fintype.equivFin (Reg n p k) (perm n p k i) = index i := by
  rw [index_eq]
  exact Equiv.apply_symm_apply (Fintype.equivFin (Reg n p k)) (place i)

theorem back_perm (j : Addr n p k) :
    (back j).1 = (perm n p k).symm ((Fintype.equivFin (Reg n p k)).symm j) := by
  rw [back_eq]
  change unplace j = unplace (Fintype.equivFin (Reg n p k) ((Fintype.equivFin _).symm j))
  rw [Equiv.apply_symm_apply]

theorem address_eq (i : Reg n p k) : address (perm n p k i) = word i := by
  apply Fin.ext
  rw [address_val,at_perm,index_eq,word_val]

theorem resolve_eq (i : Reg n p k) : resolve (Reg n p k) (word i) = some (perm n p k i) := by
  rw [← address_eq,resolve_address]

theorem roundtrip (i : Reg n p k) : back (index i) = (i,backFee n p k) := by
  rw [back_eq,index_eq,unplace_place]

end DyadicRank.StoredNumber
