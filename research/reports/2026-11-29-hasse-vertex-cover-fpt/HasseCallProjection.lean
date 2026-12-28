import HassePairedEvent
import HasseProjectionTimes

/-! Stitch the three subflows at their actual return addresses.
A single saved caller suffices throughout a visit, even on a later
order whose accumulator is nonzero. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Replay.Projection
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def callBlocks (I : Input) (d : Cut) : Blocks Event :=
  let times := durations I d
  let saved := caller (before I d)
  [(times.grid, constantEvent .grid saved),
   (times.production, constantEvent .production saved),
   (times.reconstruction, constantEvent .reconstruction saved)]

private theorem read_at (x : pairedInterpolation.Lbl) :
    pairedSite.read (pairedSite.addr x) = some x :=
  (pairedSite.read_eq _ x).mpr rfl

theorem call_blocks (I : Input) (d : Cut) (valid : Valid I d) :
    Represents pairedCode observeEdge (cfg (some pairedSite.beginAt) (before I d))
      (callBlocks I d) (cfg (some pairedSite.next) (afterCall I d)) := by
  obtain ⟨s, t, grid, production, back⟩ := duration_runs I d valid
  have first := of_site pairedSite.left caller
    (preserve_caller _ (fun _ off => (interpolation_avoids off).1))
    observeEdge (constantEvent .grid) (by
      intro x u j v eq
      have hit := read_at (.inl x)
      change pairedSite.read (pairedSite.left.addr x) = _ at hit
      simp only [observeEdge, cfg, Option.some_bind, hit, eq, constantEvent]) grid
  have mid := of_site pairedSite.right.left caller
    (preserve_caller _ (fun _ off => (interpolation_avoids off).2.1))
    observeEdge (constantEvent .production) (by
      intro x u j v eq
      have hit := read_at (.inr (.inl x))
      change pairedSite.read (pairedSite.right.left.addr x) = _ at hit
      simp only [observeEdge, cfg, Option.some_bind, hit, eq, constantEvent]) production
  have last := of_site pairedSite.right.right caller
    (preserve_caller _ (fun _ off => (interpolation_avoids off).2.2))
    observeEdge (constantEvent .reconstruction) (by
      intro x u j v eq
      have hit := read_at (.inr (.inr x))
      change pairedSite.read (pairedSite.right.right.addr x) = _ at hit
      simp only [observeEdge, cfg, Option.some_bind, hit, eq, constantEvent]) back
  have all := first.1.append (mid.1.append last.1)
  rw [mid.2, first.2] at all
  exact all

end HasseCounting.Stack.SampleSweep.Segment
