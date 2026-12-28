import MathProofs.DyadicRank.MomentReuseTail
import MathProofs.DyadicRank.MomentWirePass

/-! Split the tape at a written row. While the head is in the
suffix, the cells to its left are inaccessible to the child. -/
namespace DyadicRank.MomentPost
open MomentWire (Cells stamp)
open MomentReuse (Keeps)
variable {a : ℕ} {s t x : Cells}

def park (x s : Cells) :=
  let z := stamp x s
  ((z.1.take x.length,z.1.drop x.length),z.2)

theorem park_eq (h : x.length ≤ s.length) :
    park x s = ((x,s.drop x.length),3*x.length) := by
  simp [park,MomentWire.stamp_eq x s h]

theorem drop_slot (x t : Cells) (i : ℕ) :
    (x ++ t).drop (x.length+i) = t.drop i := by
  induction x with
  | nil => simp
  | cons b x ih => rw [List.length_cons,Nat.succ_add,List.cons_append,List.drop_succ_cons,ih]

theorem restore (h : x.length ≤ s.length) (g : Keeps a (s.drop x.length) t) :
    Keeps (x.length+a) s (x ++ t) := by
  constructor
  · rw [List.length_append,g.size,List.length_drop]
    omega
  · intro j hj
    have he : j = x.length + (j-x.length) := by omega
    rw [he,drop_slot,g.tail (j-x.length) (by omega),List.drop_drop]

end DyadicRank.MomentPost
