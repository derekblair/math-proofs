import MathProofs.DyadicRank.StoredNetSupply
import MathProofs.DyadicRank.StoredPhysicalRates

/-! Compute the private address with a full-adder chain. The
increment may produce a carry, which is retained in the result. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredNumber (Reg label label_eq labelFee place width)
open StoredPad (port space)
open Tape.Formula (File slot)
variable {m p k : ℕ}

def offset (i : Reg m p k) :=
  let a := label i
  let b := Bits.adc (width m p k) a.1 0 1
  (b.1,a.2+b.2)

def portFee (m p k : ℕ) := labelFee m p k + width m p k

theorem offset_eq (i : Reg m p k) :
    offset i = ((place i).val+1,portFee m p k) := by
  dsimp only [offset]
  rewrite [label_eq,Bits.adc_spec _ _ 0 1 (StoredNumber.fits (place i)) (by positivity) (by decide)]
  rfl

theorem offset_lt (h : ℕ) (i : Reg m p k) : (offset i).1 < space m p k h+1 := by
  have hi := (place i).isLt
  rw [offset_eq,space]
  dsimp only
  omega

def target (I : Type) (h : ℕ) (i : Reg m p k) : File I (space m p k h) × ℕ :=
  (.inr ⟨(offset i).1,offset_lt h i⟩,(offset i).2)

theorem target_eq (I : Type) (h : ℕ) (i : Reg m p k) :
    target I h i = (port I (space m p k h) i,portFee m p k) := by
  have hl : (place i).val+1 < space m p k h+1 := by
    have ht := offset_lt h i
    rw [offset_eq] at ht
    exact ht
  refine Prod.ext (congrArg Sum.inr (Fin.ext ?_)) ?_
  · change (offset i).1 = ((place i).val+1) % (space m p k h+1)
    rw [offset_eq,Nat.mod_eq_of_lt hl]
  · change (offset i).2 = portFee m p k
    rw [offset_eq]

theorem portFee_le {L : ℕ} (m p : ℕ) (hk : k+1 ≤ L) :
    portFee m p k ≤ 2*StoredPhysical.label m p L := by
  have ht := (StoredPhysical.rates m p hk).1
  unfold portFee
  have : width m p k ≤ labelFee m p k := by unfold labelFee; omega
  omega

end DyadicRank.StoredNet
