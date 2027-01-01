import MathProofs.DyadicRank.StoredPathCopy

/-! Debit the two heap probes on descent. This allows a frame to
omit the probe price while preserving the original heap fee exactly. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredPath (Heap tick parent insert emit)

def credit (c : ℕ) (t : ℕ × Heap) : ℕ × Heap := (t.1,tick t.2 c)

theorem parent_credit (A l r k c : ℕ) (s : Heap) :
    parent A l r k (tick s c) = credit c (parent A l r k s) := by
  simp only [parent,tick,emit,credit]
  congr 2; omega

theorem parent_paid (A l r c : ℕ) (s : Heap) :
    parent A l r 0 (tick s c) = parent A l r c s := by
  simp only [parent,tick,emit]
  congr 2; omega

theorem insert_credit (A x y d j p c : ℕ) (s : Heap) :
    insert A x y d j p (tick s c) = credit c (insert A x y d j p s) := by
  induction d generalizing p j with
  | zero =>
    simp only [StoredPath.insert,credit,tick,emit]
    congr 2; omega
  | succ d ih =>
    by_cases h : j%2 = 0 <;>
      simp only [StoredPath.insert,h,ite_true,ite_false,ih,credit,parent_credit,
        show (tick s c).mem = s.mem from rfl]

end DyadicRank.StoredStack
