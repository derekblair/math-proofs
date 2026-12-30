import MathProofs.DyadicRank.StoredStackWalk

/-! The stack is a separate bank. Its read/write charge is exact.
The original root, heap and heap fee survive as equalities, so the
caller may reuse all existing insertion theorems. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredPath (Heap)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A d : ℕ} {m : Bank}

theorem run_spec (x y j p : ℕ) (s : Heap) (hm : capacity A d ≤ m.size)
    (ha : capacity A d < 2^A) :
    let z := run A x y d j p s m
    z.tree = StoredPath.insert A x y d j p s ∧
    Window 1 (capacity A d) m z.stack.mem ∧ z.stack.cost = d*step A := by
  have hf : Room A d ⟨0,1,m,0⟩ := ⟨Nat.zero_lt_succ 0,hm,ha⟩
  obtain ⟨he,hb⟩ := walk_spec x y j p s hf
  exact ⟨he,hb.edit,hb.cost.trans (Nat.zero_add _)⟩

theorem restored (x y j p : ℕ) (s : Heap) (hm : capacity A d ≤ m.size)
    (ha : capacity A d < 2^A) :
    let z := run A x y d j p s m
    z.stack.top = 0 ∧ z.stack.next = 1 ∧ capacity A d ≤ z.stack.mem.size := by
  have hf : Room A d ⟨0,1,m,0⟩ := ⟨Nat.zero_lt_succ 0,hm,ha⟩
  have hb := (walk_spec x y j p s hf).2
  exact ⟨hb.top,hb.next,hm.trans_eq hb.edit.size.symm⟩

end DyadicRank.StoredStack
