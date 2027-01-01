import HasseInteriorRuns
import HasseDivisionProbes

/-! On the original file, check consecutive bands up to a specified
absolute cut. The first read gives a candidate length. Each repeated
band must pass the constant-span test, including the return label.
Single transitions can change the carry or the digit being read. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input} {keep : ℕ → Bool}

private def piece (p : Recorder I keep) (remaining : ℕ) : Option (Passage p) := do
  let l ← p.state.pc
  let r ← band pairedCode pairedMatch 0 l p.state.stacks
  let n := min remaining (r.2.2.1.size 0)
  if n = 1 then return Passage.issue p 1
  Passage.constant p n

private def traverse (stop : ℕ) : ℕ → (p : Recorder I keep) → Option (Passage p)
  | 0,_ => none
  | fuel+1,p => do
    let a ← piece p (stop-p.state.acc.steps)
    let t := a.next.state.acc.steps
    if t = stop then return a
    if t ≤ p.state.acc.steps ∨ stop < t then none
    else do
      let b ← traverse stop fuel a.next
      return a.append b

/-- The clock check is independent of the band fuel. In particular
a partial traversal cannot supply a receipt for a longer interval. -/
def readGap (p : Recorder I keep) (lo hi fuel : ℕ) : Option (Passage p) := do
  let a ← traverse hi fuel p
  if p.state.acc.steps = lo ∧ lo < hi ∧ a.next.state.acc.steps = hi then
    return a
  else none

variable {p : Recorder I keep} {a : Passage p} {fuel : ℕ}

theorem complete {lo hi : ℕ} (ok : readGap p lo hi fuel = some a) :
    p.state.acc.steps = lo ∧ lo < hi ∧ a.next.state.acc.steps = hi ∧
      (unpack (encode a.parts)).length = hi-lo ∧
      ∀ j < hi-lo, (unpack (encode a.parts))[j]? = (allCodes I)[lo+j]? := by
  cases h : traverse hi fuel p with
  | none => simp [readGap,h] at ok
  | some b =>
    have test : (if p.state.acc.steps = lo ∧ lo < hi ∧ b.next.state.acc.steps = hi
        then some b else none) = some a := by simpa [readGap,h] using ok
    split at test
    · rename_i pass
      obtain ⟨start,pos,finish⟩ := pass
      have eq := Option.some.inj test
      subst a
      refine ⟨start,pos,finish,?_,?_⟩
      · rw [unpack_encode]
        have len := b.duration
        omega
      · intro j lt
        rw [at_step b j (by omega),start]
    · contradiction

open DivisionGaps.Probes in
/-- The compiled path itself must contain two zero reads and two
zero writes, even if the observation crossed several band cuts. -/
theorem sample_compiled (k : ℕ) (h : k < 196)
    (ok : readGap p (lo k) (hi k) fuel = some a)
    (runs : encode a.parts = [(793,hi k-lo k)]) (depth j : ℕ) (lt : j < hi k-lo k) :
    ∃ x, inspectAt I depth (lo k+j) = some x ∧ CompiledAt I (lo k+j) x ∧
      (x.result.2.2.map Prod.snd) = [1,1,3,3] ∧
      (DivisionGaps.localWords DivisionGaps.width)[lo k+j-DivisionGaps.Probes.start k]? = some x.code := by
  obtain ⟨beginAt,_,endAt,_,_⟩ := complete ok
  obtain ⟨x,hit,step,word⟩ := compiled a depth j (by omega)
  rw [beginAt] at hit step
  rw [runs,unpack,List.flatMap_singleton,List.getElem?_replicate_of_lt lt] at word
  have eq := (Option.some.inj word).symm
  have digits : (x.result.2.2.map Prod.snd).reverse = [3,3,1,1] := by
    apply Replay.Actions.number_injective
    exact eq
  refine ⟨x,hit,step,?_,by rw [prediction k j h lt,eq]⟩
  rewrite [← List.reverse_reverse (x.result.2.2.map Prod.snd),digits]
  rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
