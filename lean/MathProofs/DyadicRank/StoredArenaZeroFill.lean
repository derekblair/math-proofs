import MathProofs.DyadicRank.StoredArenaCopy
import MathProofs.DyadicRank.StoredOrderControl

/-! A bank can start empty. The remaining count runs down as the
append position runs up. Both are bounded words, including the
exclusive end. A final empty tag ends the loop. -/
noncomputable section
namespace DyadicRank.StoredArena
open Arena (Word narrow narrow_ok)
open StoredOrder (counter remaining smaller retreat_eq off)
open Radix.PrimeTape (retreat)
open MomentPacked.Cursor (step step_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A k w : ℕ}

def zeroFee (A : ℕ) := (A+2)+A+A+1

def zeroLoop (c : Option (Word A)) (z : Block A) : Block A :=
  match c with
  | none => {z with cost := z.cost+1}
  | some x =>
    let r := retreat x
    let t := step z.pos
    zeroLoop r.1 ⟨z.bank.push off,t.1,z.cost+((A+2)+t.2+r.2+1)⟩
termination_by remaining c
decreasing_by exact smaller x

theorem zeroLoop_eq (p : ℕ) (h : k+w < 2^A) :
    zeroLoop (counter A w) ⟨Array.replicate k off,addr A k,p⟩ =
      ⟨Array.replicate (k+w) off,addr A (k+w),p+w*zeroFee A+1⟩ := by
  induction w generalizing k p with
  | zero => simp [counter,zeroLoop]
  | succ w ih =>
    have hw : w < 2^A := by omega
    rw [counter,zeroLoop]
    simp only [retreat_eq,narrow_ok _ _ hw,step_eq,← Array.replicate_succ]
    rw [ih _ (by omega),Nat.add_right_comm k 1 w,Nat.add_assoc k,Nat.succ_mul,
      zeroFee,Nat.add_right_comm p (A+2+A+A+1),Nat.add_assoc p]

def zeroFill (A w : ℕ) : Block A :=
  let c := retreat (narrow A w)
  zeroLoop c.1 ⟨Array.emptyWithCapacity w,addr A 0,c.2⟩

theorem zeroFill_eq (h : w < 2^A) :
    zeroFill A w = ⟨Array.replicate w off,addr A w,w*zeroFee A+(A+1)⟩ := by
  have ht := zeroLoop_eq (A := A) (k := 0) (w := w) A (by simpa using h)
  simp only [Nat.zero_add,Array.replicate_zero] at ht
  simp only [zeroFill,retreat_eq,narrow_ok _ _ h,Array.emptyWithCapacity_eq,ht]
  rw [Nat.add_comm A (w*zeroFee A),Nat.add_assoc]

end DyadicRank.StoredArena
