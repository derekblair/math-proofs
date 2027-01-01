import HasseGapWindowTest
import HasseProbeTransition

/-! Test jobs directly against the old observation windows. Recover
every prefix of sample 2 from the same initial ledger and dispatch. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def fresh (stop : ℕ) (xs : Issued.Ranges) (m n : ℕ) :=
  (segment m n).all fun p => Issued.bracketed stop xs (Probes.lo p) (Probes.hi p)

variable {I : Input} {xs : Issued.Ranges} {stop prior m n : ℕ}

theorem fresh_iff (old : Issued.count stop xs = some prior) :
    fresh stop xs m n = true ↔
      ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ Issued.gaps stop xs := by
  simp only [fresh,List.all_eq_true,Issued.bracketed_iff old]

theorem third_sample (run : Dispatched I 2) (old : Issued.count stop xs = some prior)
    (test : fresh stop xs 6 9 = true) :
    Transition I stop prior xs 6 7 ∧ Transition I stop prior xs 6 8 ∧
      Transition I stop prior xs 6 9 := by
  have all := one_sample (m := 6) (n := 9) (by decide) run
    (by decide) (by decide) (by decide) old ((fresh_iff old).mp test)
  exact ⟨all 7 (by decide) (by decide),all 8 (by decide) (by decide),
    all 9 (by decide) (by decide)⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
