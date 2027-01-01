import MathProofs.DyadicRank.StoredNumberPrepare

/-! Forward seed words are indexed by the measured inverse. The answer
seed uses a subtraction followed by a zero test on the low bits.
Both carry comparisons are valid even at zero address width. -/
noncomputable section
namespace DyadicRank.StoredNumber
open StoredJet (Site)
open Tape.Formula (slot)
variable {n p k : ℕ}

def hot (j : Addr n p k) :=
  let a := width n p k
  let u := cut j
  let v := Bits.adc a (u.1 % 2^a) (2^a-1) 0
  (if u.1 < 2^a then 0 else if v.1 < 2^a then 1 else 0,u.2+v.2+1)

def hotFee (n p k : ℕ) :=
  let a := width n p k
  a+a+1+a+1

theorem hot_eq (j : Addr n p k) :
    hot j = ((if j.val = (2+p)*n then 1 else 0),hotFee n p k) := by
  let a := width n p k
  have hp : 0 < 2^a := by positivity
  have hv := Bits.adc_spec a ((cut j).1 % 2^a) (2^a-1) 0 (Nat.mod_lt _ hp)
    (by omega) (by decide)
  dsimp only [hot,hotFee]
  rw [hv,(cut_eq j).2]
  refine Prod.ext ?_ rfl
  change (if (cut j).1 < 2^a then 0 else
    if (cut j).1 % 2^a+(2^a-1)+0 < 2^a then 1 else 0) = (if j.val = (2+p)*n then 1 else 0)
  by_cases h : (cut j).1 < 2^width n p k
  · rw [ite_eq_left h,ite_eq_right (Nat.ne_of_lt ((test j).mp h))]
  · have hn := mt (test j).mpr h
    rw [ite_eq_right h,low _ h]
    change (if j.val-(2+p)*n+(2^a-1)+0 < 2^a then 1 else 0) = _
    exact if_congr (by omega) rfl rfl

theorem hot_perm (j : Addr n p k) :
    (hot j).1 = if (Fintype.equivFin (Reg n p k)).symm j =
      perm n p k (slot (Site n p) k 0) then 1 else 0 := by
  have he : ((Fintype.equivFin (Reg n p k)).symm j = perm n p k (slot (Site n p) k 0)) ↔
      j.val = (2+p)*n := by
    rw [← (Fintype.equivFin (Reg n p k)).injective.eq_iff,
      Equiv.apply_symm_apply,at_perm,index_eq,← answer n p k]
    exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  simp only [hot_eq,he]

end DyadicRank.StoredNumber
