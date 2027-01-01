import MathProofs.DyadicRank.MomentWireBlock

/-! Two heads, initially one answer apart. Each cell step reads
twice, chooses one bit, writes once and advances and returns both
heads. Only the first head writes. The continuation starts at the
next pair of words, without a second traversal to find the tails. -/
namespace DyadicRank.MomentSplice
open MomentWire (Cells)

abbrev Pass := Cells → Cells → Cells × ℕ

def copy (c : Bool) (k : Pass) : ℕ → Pass
  | 0, s, t => k s t
  | b+1, x :: s, y :: t =>
    let z := copy c k b s t
    ((if c then y else x) :: z.1,z.2+8)
  | _+1, s, _ => (s,1)

theorem copy_eq (c : Bool) (k : Pass) (x y s t : Cells) (h : x.length = y.length) :
    copy c k x.length (x ++ s) (y ++ t) =
      ((if c then y else x) ++ (k s t).1,(k s t).2+8*x.length) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [copy]
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have he : x.length = y.length := Nat.succ.inj h
      cases c <;> simp [copy,ih y he,Nat.mul_succ,Nat.add_assoc]

def weave (b : ℕ) : List Bool → Pass
  | [], s, _ => (s,0)
  | c :: cs, s, t =>
    let z := copy c (fun u v => weave b cs u v) b s t
    (z.1,z.2+1)

end DyadicRank.MomentSplice
