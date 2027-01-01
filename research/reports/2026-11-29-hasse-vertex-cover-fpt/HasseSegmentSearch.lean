import HasseSegmentSeek

/-! Find the ordinary distances by following the compiled controllers.
Look for the next canonical entry configuration, then splice the exact
coefficient into its continuation. The final check runs in both programs. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {L : Type} {P : Program Bus (Label L)}

/-- Compute the target subtotal once per successful tuple. Record the
actual accumulator read at the matched entry and the observed distance,
subtracting the adaptive dispatch if present. -/
def nextCut (site : Site P pairedInterpolation) (I : Input) (extra j fuel : ℕ)
    (pc : Option (Label L)) (cells : Replay.Cells Bus) :
    Option (ℕ × Cut × Replay.Cells Bus) :=
  match seek site I ⟨0, j, partialSum I j⟩ fuel pc cells with
  | none => none
  | some (spare, v) =>
    if fuel-spare < extra then none else
      let d : Cut := ⟨fuel-spare-extra, j, value (Replay.store v (.work .acc))⟩
      some (spare, d, Replay.write (.work .out) (resultWord I d) v)

/-- The inner loop consumes one transition per instruction. The outer
recursion consumes one index even for a zero-distance cut. -/
def discoverFrom (site : Site P pairedInterpolation) (I : Input) (extra : ℕ) :
    List ℕ → ℕ → Option (Label L) → Replay.Cells Bus → Option Schedule
  | [], fuel, pc, cells => finishSearch P fuel pc cells
  | j :: js, fuel, pc, cells =>
    match nextCut site I extra j fuel pc cells with
    | none => none
    | some (spare, d, v) =>
      (discoverFrom site I extra js spare (some site.next) v).map fun w =>
        {w with cuts := d :: w.cuts}

def discover (site : Site P pairedInterpolation) (I : Input) (extra fuel : ℕ) :
    Option Schedule :=
  discoverFrom site I extra (Loop.indices I) fuel (some .header)
    (Replay.initial Private (encodeInput I))

/-- The input supplies no distances, call stores or proposed answer. -/
def search (I : Input) (fuel : ℕ) : Option Schedule :=
  match discover pairedSite I 0 fuel with
  | none => none
  | some w => if canonical I w then some w else none

theorem search_checked {I : Input} {fuel : ℕ} {w : Schedule} (ok : search I fuel = some w) :
    canonical I w = true := by
  unfold search at ok
  cases h : discover pairedSite I 0 fuel with
  | none => simp [h] at ok
  | some v =>
    by_cases good : canonical I v = true
    · have eq : v = w := by simpa [h, good] using ok
      exact eq ▸ good
    · simp [h, good] at ok

theorem search_exact {I : Input} {fuel : ℕ} {w : Schedule} (ok : search I fuel = some w) :
    w.word = encodeCount (count I) ∧ w.cuts.map Cut.index = Loop.indices I ∧
      w.cuts.map Cut.acc = (Loop.indices I).map (Loop.subtotal I) ∧
      both I w.word w.last w.cuts = true := by
  obtain ⟨⟨order, sums⟩, a⟩ := (canonical_iff I w).mp (search_checked ok)
  exact ⟨(both_cutoffs a).1, order, sums, a⟩

theorem search_agrees {I : Input} {m n : ℕ} {v w : Schedule}
    (a : search I m = some v) (b : search I n = some w) : v = w :=
  canonical_unique I (search_checked a) (search_checked b)

end HasseCounting.Stack.SampleSweep.Segment
