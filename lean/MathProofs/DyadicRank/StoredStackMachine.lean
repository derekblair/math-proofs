import MathProofs.DyadicRank.StoredStackFrame
import MathProofs.DyadicRank.StoredStackTick

/-! Two tail recursions suffice. On the return pass the only tree
state is the newly built subtree. The stack supplies both the old
sibling and the direction of each join. -/
noncomputable section
namespace DyadicRank.StoredStack
open StoredPath (Heap tick emit parent)
open StoredTrie (follow)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

structure Result where
  tree : ℕ × Heap
  stack : Stack

def descend (A x y : ℕ) : ℕ → ℕ → ℕ → Heap → Stack → Result
  | 0, _, _, s, f => ⟨(s.endPos,emit A x y 1 s),f⟩
  | d+1, j, p, s, f =>
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    let child := if j%2 = 0 then l.1 else r.1
    let other := if j%2 = 0 then r.1 else l.1
    descend A x y d (j/2) child (tick s (l.2+r.2)) (push A other (j%2) f)

def join (A r b : ℕ) (t : ℕ × Heap) :=
  if b = 0 then parent A t.1 r 0 t.2 else parent A r t.1 0 t.2

def pop (A : ℕ) (v : Result) : Result :=
  let f := v.stack
  let z := read A f.mem f.top
  ⟨join A z.sibling z.side v.tree,⟨z.prev,f.top,f.mem,f.cost+z.price+1⟩⟩

def ascend (A : ℕ) : ℕ → Result → Result
  | 0, z => z
  | d+1, z => ascend A d (pop A z)

theorem ascend_succ (A d : ℕ) (z : Result) :
    ascend A (d+1) z = pop A (ascend A d z) := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => exact ih (pop A z)

def walk (A x y d j p : ℕ) (s : Heap) (f : Stack) :=
  ascend A d (descend A x y d j p s f)

theorem walk_succ (A x y d j p : ℕ) (s : Heap) (f : Stack) :
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    let child := if j%2 = 0 then l.1 else r.1
    let other := if j%2 = 0 then r.1 else l.1
    walk A x y (d+1) j p s f =
      pop A (walk A x y d (j/2) child (tick s (l.2+r.2)) (push A other (j%2) f)) :=
  ascend_succ _ _ _

def run (A x y d j p : ℕ) (s : Heap) (m : Bank) : Result :=
  walk A x y d j p s ⟨0,1,m,0⟩

end DyadicRank.StoredStack
