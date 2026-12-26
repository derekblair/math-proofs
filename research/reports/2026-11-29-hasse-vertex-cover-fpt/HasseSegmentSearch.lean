import HasseSegmentUnique

/-! Find the ordinary distances by following real control labels, then
validate the proposed schedule in both controllers. A search can time
out. Acceptance does not depend on trusting the search procedure. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- The budget pays for ordinary transitions, including dispatch and
halt. A cut takes the next expected tuple index, reads the accumulator
from the actual store and checks every stack before resuming. -/
def discover {L : Type} {P : Program Bus (Label L)} (site : Site P pairedInterpolation)
    (I : Input) (extra fuel : ℕ) : Option Schedule := Id.run do
  let mut pc : Option (Label L) := some .header
  let mut cells := Replay.initial Private (encodeInput I)
  let mut js := Loop.indices I
  let mut cuts : List Cut := []
  let mut steps := 0
  for _ in [0:fuel] do
    if atInterpolation site pc then
      let j :: tail := js | return none
      if steps < extra then return none
      let d : Cut := ⟨steps-extra, j, value (Replay.store cells (.work .acc))⟩
      unless atCall site I d (0, pc, cells) do return none
      cuts := d :: cuts
      js := tail
      steps := 0
      pc := some site.next
      cells := Replay.write (.work .out) (resultWord I d) cells
    let some i := pc | return none
    let next := Replay.issue (P i) cells
    steps := steps+1
    pc := next.1
    cells := next.2
    if pc.isNone then
      let word := Replay.store cells .output
      unless js.isEmpty && Replay.accepts (0, pc, cells) word do return none
      return some ⟨word, steps, cuts.reverse⟩
  return none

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
