import MathProofs.DyadicRank.StoredSynthReverse

/-! Emit a discovered expression into a supplied suffix. Each
instruction is consed once, including the two for an input copy.
No concatenation of completed subtrees occurs in the emitter. -/
namespace DyadicRank.StoredSynth
open Tape Tape.Formula
variable {I : Type}

def emitTo (k : ℕ) : Formula I → ℕ → Code (File I k) → Code (File I k)
  | .lit z, s, tail => (slot I k s,.const z) :: tail
  | .leaf i, s, tail =>
    let j := slot I k s
    (j,.const 1) :: (j,.mul j (.inl i)) :: tail
  | .node m a b, s, tail =>
    let j := slot I k s
    let l := slot I k (s+1)
    let g := if m then Gate.mul j l else Gate.add j l
    emitTo k a s (emitTo k b (s+1) ((j,g) :: tail))

theorem emitTo_eq (k : ℕ) (f : Formula I) (s : ℕ) (tail : Code (File I k)) :
    emitTo k f s tail = emit k f s ++ tail := by
  induction f generalizing s tail with
  | lit z => rfl
  | leaf i => rfl
  | node m a b ih ig =>
    rw [emitTo,emit,ih,ig,List.append_assoc,List.append_assoc,List.singleton_append]

theorem scratch (f : Formula I) : f.peak+1 ≤ f.size := by
  induction f with
  | lit z => exact le_rfl
  | leaf i => exact Nat.le_succ 1
  | node m a b ha hb =>
    rw [peak,size]
    omega

end DyadicRank.StoredSynth
