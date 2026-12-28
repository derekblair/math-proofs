import MathProofs.DyadicRank.MomentJointSum
import MathProofs.DyadicRank.MomentSpliceStream

/-! Decode a pair of words and emit the digits of their sum.
The left suffix is returned when the last word has been seen.
Charge twelve operations per bit for the two reads, one write,
head movement and staging, in addition to the two adder counts. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Arena (Word)
open MomentSplice (atWord image image_cons)
open MomentWire (Cells digits fetch fetch_digits dump word)
variable {m b : ℕ}

def zipSum (b : ℕ) : ℕ → Cells → Cells → Cells × ℕ
  | 0, s, _ => (s,0)
  | m+1, s, t =>
    let x := fetch (b+1) s
    let y := fetch (b+1) t
    let w := sumWord x.1 y.1
    let v := zipSum b m x.2 y.2
    (digits (b+1) w.1 ++ v.1,v.2+(12*(b+1)+w.2))

def pairFee (b : ℕ) := 12*(b+1)+((b+1)+(b+2))

theorem zip_image (x y : Fin m → Word (b+1)) (s t : Cells) :
    zipSum b m (image x ++ s) (image y ++ t) =
      (image (fun i => (sumWord (x i) (y i)).1) ++ s,m*pairFee b) := by
  induction m with
  | zero => simp [image,MomentWire.stream,zipSum]
  | succ m ih =>
    rw [image_cons x,image_cons y,image_cons,List.append_assoc,List.append_assoc,
      List.append_assoc,zipSum]
    simp only [fetch_digits,ih,sum_columns,Nat.succ_mul,pairFee]

def sumImage (m : ℕ) (x y : Array (Word (b+1))) :=
  Array.ofFn fun i : Fin m => (sumWord (atWord x i) (atWord y i)).1

theorem sum_size (m : ℕ) (x y : Array (Word (b+1))) : (sumImage m x y).size = m := by
  rw [sumImage,Array.size_ofFn]

theorem zip_dump (x y : Array (Word (b+1))) (s t : Cells) (hx : x.size = m) (hy : y.size = m) :
    zipSum b m (dump (word (b+1)) x ++ s) (dump (word (b+1)) y ++ t) =
      (dump (word (b+1)) (sumImage m x y) ++ s,m*pairFee b) := by
  rw [MomentSplice.dump_eq x hx,MomentSplice.dump_eq y hy,zip_image]
  simp only [image,dump,sumImage,Array.toList_ofFn]

end DyadicRank.MomentJoint
