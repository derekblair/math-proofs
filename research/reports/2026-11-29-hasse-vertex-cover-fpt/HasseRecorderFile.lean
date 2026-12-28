import HassePairedEvents

/-! Move the hot arithmetic registers to the front of the linked
file at a phase boundary. Only the search order changes. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K]

private def promote (k : K) (v : File K) : File K :=
  (k,read k v) :: v.filter (fun p => p.1 != k)

private theorem read_promote (x k : K) (v : File K) :
    read x (promote k v) = read x v := by
  by_cases same : x = k
  · simp [promote,read,same]
  simp only [promote,read,ite_eq_right same]
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨j,t⟩ := p
    by_cases eq : j = k
    · subst j
      simp [read,same,ih]
    · simp [read,eq,ih]

def prioritize (ks : List K) (v : File K) : File K := ks.foldr promote v

theorem read_prioritize (ks : List K) (v : File K) (x : K) :
    read x (prioritize ks v) = read x v := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change read x (promote k (prioritize ks v)) = _
    rw [read_promote,ih]

def reorder (ks : List K) (s : State K L Tally) : State K L Tally :=
  ⟨s.pc,prioritize ks s.stacks,s.acc⟩

theorem Tracks.reorder {P : Program K L} {es : List (Edge K L)} {t : Store K}
    {keep : ℕ → Bool} {s : State K L Tally} {rev : Events}
    (h : Tracks P es t keep s rev) (ks : List K) :
    Tracks P es t keep (Batch.reorder ks s) rev := by
  have mem : memory (prioritize ks s.stacks) 0 = memory s.stacks 0 := by
    funext x
    rw [memory,memory,read_prioritize]
  refine ⟨⟨?_,?_⟩,h.order⟩
  · dsimp only [Batch.reorder]
    rw [mem]
    exact h.path.remaining
  · dsimp only [Accounted,Batch.reorder]
    rw [mem]
    exact h.path.counts

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def prioritizeFile {I : Input} {keep : ℕ → Bool} (p : Recorder I keep)
    (ks : List Bus) : Recorder I keep :=
  ⟨reorder ks p.state,p.rev,p.valid.reorder ks⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Recorder
