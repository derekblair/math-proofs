import MathProofs.DyadicRank.StoredStackMachine

/-! The deeper excursion modifies only a suffix above the frame.
Reading the protected fields restores the exact caller cursors.
The overwritten suffix remains available for immediate reuse. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredTrie (stride buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Window)
variable {A d r b : ℕ} {f : Stack} {z : Result}

structure Back (A d : ℕ) (f g : Stack) : Prop where
  top : g.top = f.top
  next : g.next = f.next
  edit : Window f.next (f.next+d*stride A) f.mem g.mem
  cost : g.cost = f.cost+d*step A

theorem pop_spec (hf : Room A (d+1) f) (hr : r < 2^A) (hb : b < 2^1)
    (hz : Back A d (push A r b f) z.stack) :
    (pop A z).tree = join A r b z.tree ∧ Back A (d+1) f (pop A z).stack := by
  let g := push A r b f
  obtain ⟨_,ht,he,hc,hw,hp⟩ := push_spec hf hr hb
  have hd : read A z.stack.mem z.stack.top = ⟨f.top,r,b,buildRate A⟩ := by
    rw [hz.top]
    exact read_eq (hc.preserve hz.edit (Nat.le_add_right _ _))
  have hu : g.next+d*stride A = f.next+(d+1)*stride A := by
    dsimp only [g]
    rw [he,Nat.succ_mul]
    omega
  have hv : Window f.next (f.next+(d+1)*stride A) f.mem z.stack.mem := by
    rw [← hu]
    exact (hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (hz.edit.widen ((Nat.le_add_right _ _).trans_eq he.symm) le_rfl)
  dsimp only [pop]
  rw [hd]
  refine ⟨rfl,rfl,hz.top.trans ht,hv,?_⟩
  dsimp only
  rw [hz.cost,hp,Nat.succ_mul,step]
  omega

end DyadicRank.StoredStack
