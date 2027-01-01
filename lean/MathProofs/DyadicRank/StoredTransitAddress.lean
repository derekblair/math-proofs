import MathProofs.DyadicRank.StoredOffsetWord

/-! All callee addresses, including writable sites, occupy a single
interval in the caller. Compute its origin once with carry in one.
On a saved local label there is no case distinction by register kind. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (Word narrow narrow_ok)
open StoredJet (Site)
open StoredNumber (Reg place width word word_val fits)
open StoredPad (space port)
open StoredOffset (Frame route locate_spec)
open StoredBuild.Block (shift)
open Tape.Formula (slot)
variable {m n p u h k b c : ℕ}

def dest (n : ℕ) (a : Frame k (space m p u h)) (i : Reg m p u) : Reg n p k :=
  route a (port (Site n p) (space m p u h) i)

theorem dest_val (n : ℕ) (a : Frame k (space m p u h)) (i : Reg m p u) :
    (place (dest n a i)).val = (2+p)*n + a.base.val + 1 + (place i).val := by
  have hd : (place i).val+1 ≤ space m p u h := by
    have := (place i).isLt
    unfold space
    omega
  have hk : a.base.val+((place i).val+1) < k+1 := by have := a.room; omega
  rw [dest,(locate_spec a _).1]
  change (2+p)*n + (a.base.val + ((place i).val+1) % (space m p u h+1)) % (k+1) = _
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hd),Nat.mod_eq_of_lt hk]
  omega

def origin (n p k : ℕ) (x : Word (Batch.bits k)) :=
  narrow (width n p k) (Bits.adc (width n p k) ((2+p)*n) x.val 1).1

def offset (d : Word c) (v : Word b) : Word c :=
  narrow c (Bits.adc c d.val v.val 0).1

theorem offset_eq (n : ℕ) (a : Frame k (space m p u h)) (i : Reg m p u) :
    offset (origin n p k a.base) (word i) = word (dest n a i) := by
  have ht := fits (place (dest n a i))
  rw [dest_val] at ht
  have hx : a.base.val < 2^width n p k := by omega
  have ho : (origin n p k a.base).val = (2+p)*n+a.base.val+1 := by
    rw [origin,Bits.adc_spec _ _ _ 1 (StoredNumber.base_lt n p k) hx (by decide)]
    exact narrow_ok _ _ (by omega)
  apply Fin.ext
  rw [word_val,dest_val,offset,word_val,
    Bits.adc_spec _ _ _ 0 (origin n p k a.base).isLt (by omega) (by decide)]
  simp only [ho,Nat.add_zero,narrow_ok _ _ ht]

end DyadicRank.StoredTransit
