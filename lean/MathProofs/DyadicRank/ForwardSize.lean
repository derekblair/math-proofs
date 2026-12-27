import MathProofs.DyadicRank.ForwardLoad

/-! On a successful first borrow, add the template slope only once
per image of a longest job. A failed borrow ends the loop. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec)
open Radix.PrimeTape (retreat retreat_zero retreat_succ)
open Template (Block program slope)
open Packed (Builder)
open Route (Input)
variable {n p B L : ℕ}

def grow (stride : ℕ) (left : Word B) (top : Word L) (bill : ℕ) : Word L × ℕ :=
  match h : (retreat left).1 with
  | none => (top,bill+(B+1))
  | some next =>
    let t := advance L top.val stride
    grow stride next t.1 (bill+(B+1+t.2))
termination_by left.val
decreasing_by exact Linked.retreat_lt h

def sizeFee (B L d : ℕ) := d*(B+1+L)+(B+1)

theorem grow_spec (stride d : ℕ) (left : Word B) (top : Word L) (bill : ℕ)
    (hd : left.val = d) (ht : top.val+stride*d < 2^L) :
    let z := grow stride left top bill
    z.1.val = top.val+stride*d ∧ z.2 = bill+sizeFee B L d := by
  induction d generalizing left top bill with
  | zero =>
    rw [grow]
    split
    · simp [sizeFee]
    · rename_i v hv
      rw [retreat_zero left hd] at hv
      cases hv
  | succ d ih =>
    have he := retreat_succ left d hd
    have hl : d < 2^B := (Nat.lt_succ_self d).trans (hd.symm.trans_lt left.isLt)
    rw [Nat.mul_succ] at ht
    have ha := advance_spec (L := L) (x := top.val) (y := stride) (by omega)
    rw [grow]
    split
    · rename_i hv
      rw [he] at hv
      cases hv
    · rename_i v hv
      rw [he] at hv
      have hv' : v.val = d := by rw [← Option.some.inj hv,narrow_ok _ _ hl]
      obtain ⟨hs,hc⟩ := ih v (advance L top.val stride).1
        (bill+(B+1+(advance L top.val stride).2)) hv' (by rw [ha.2]; omega)
      refine ⟨hs.trans ?_,hc.trans ?_⟩
      · rw [ha.2,Nat.mul_succ]
        omega
      · simp only [ha.1,sizeFee,Nat.succ_mul d (B+1+L)]
        omega

def frameSize (code : List (Block p)) (d : Word (width n)) :=
  grow (slope code) d (narrow (stackWidth n p) (code.length+1)) 0

def resize (code : List (Block p)) (d : Word (width n)) (z : Builder n (width n)) :
    Builder n (stackWidth n p) × ℕ :=
  let t := frameSize (n := n) code d
  (⟨z.table,z.count,z.used,t.1,z.fee⟩,t.2)

theorem resize_spec (N : Input n) (p : ℕ) (d : Word (width n))
    (hd : (load N p).1.peak.val = d.val+1) :
    let t := resize (program p) d (load N p).1
    t.1.peak.val = programDepth N p ∧
      t.2 = sizeFee (width n) (stackWidth n p) d.val ∧
      d.val ≤ min n (Packed.imageCount N p) := by
  have h := covers N p
  have he := (loaded N p).2.1.symm.trans hd
  have hr := depth_eq h he
  have ht := hr.trans_lt ((programDepth_le N p).trans_lt (addresses n p).2)
  let start := narrow (stackWidth n p) ((program p).length+1)
  have hs : start.val = (program p).length+1 := narrow_ok _ _ (by omega)
  obtain ⟨hv,hc⟩ := grow_spec (slope (program p)) d.val d start 0 rfl (by rw [hs]; omega)
  refine ⟨hv.trans ?_,hc.trans (zero_add _),?_⟩
  · rw [hs,← hr]
    omega
  · exact Nat.le_of_succ_le_succ (he.symm.trans_le (high_bound h))

end DyadicRank.Sieve.Pinned.Discovery.Forward
