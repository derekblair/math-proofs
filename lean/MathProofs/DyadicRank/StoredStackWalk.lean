import MathProofs.DyadicRank.StoredStackPop

/-! Stack correctness does not need a validity invariant for the
heap. Every pointer produced by a child read fits the field width,
including null returns and reads from arbitrary old bits. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredPath (Heap tick)
open StoredTrie (follow)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A d : ℕ} {f : Stack}

theorem follow_fits (A p i : ℕ) (m : Bank) :
    (follow A m p i).1 < 2^A := by
  unfold follow
  dsimp only
  split
  · exact Nat.two_pow_pos _
  · unfold StoredTrie.field
    dsimp only
    exact Fin.isLt _

theorem rebuild (A x y d j p : ℕ) (s : Heap) :
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    let child := if j%2 = 0 then l.1 else r.1
    let other := if j%2 = 0 then r.1 else l.1
    join A other (j%2) (StoredPath.insert A x y d (j/2) child (tick s (l.2+r.2))) =
      StoredPath.insert A x y (d+1) j p s := by
  dsimp only
  rw [insert_credit]
  by_cases h : j%2 = 0 <;>
    simp only [StoredPath.insert,join,credit,h,ite_true,ite_false,parent_paid]

theorem walk_spec (x y j p : ℕ) (s : Heap) (hf : Room A d f) :
    let z := walk A x y d j p s f
    z.tree = StoredPath.insert A x y d j p s ∧ Back A d f z.stack := by
  induction d generalizing j p s f with
  | zero =>
    exact ⟨rfl,rfl,rfl,Window.refl _ _ _,by simp [walk,ascend,descend]⟩
  | succ d ih =>
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    let child := if j%2 = 0 then l.1 else r.1
    let other := if j%2 = 0 then r.1 else l.1
    have ho : other < 2^A := by
      unfold other
      split
      · exact follow_fits _ _ _ _
      · exact follow_fits _ _ _ _
    have ht : j%2 < 2^1 := Nat.mod_lt _ (by decide)
    obtain ⟨he,hz⟩ := ih (j/2) child (tick s (l.2+r.2)) (push_spec hf ho ht).1
    obtain ⟨hu,hv⟩ := pop_spec hf ho ht hz
    dsimp only
    rw [walk_succ]
    refine ⟨hu.trans ?_,hv⟩
    rw [he]
    exact rebuild A x y d j p s

end DyadicRank.StoredStack
