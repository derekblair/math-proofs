import HassePairedObservation

/-! A full header-to-halt path given by independently evaluated
indices. Even when adjacent queries start from different checkpoints,
the two decoded configurations must be one compiled transition apart. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def frameAt (I : Input) (j : ℕ) : Config Bus (Label pairedBody.Lbl) :=
  let r := locate I j
  cfg r.1 (Packed.unpack r.2)

private theorem located_steps (I : Input) {j : ℕ} (le : j ≤ pairedTicks I) :
    (flip bind (Turing.TM2.step (fun l => compile (pairedCode l))))^[j]
      (some (cfg (some .header) (slots (encodeInput I) [] [] []))) = some (frameAt I j) := by
  obtain ⟨a, bound, tr, spent⟩ := locate_spec I j
  have same : a = j := by
    by_cases stop : (locate I j).1 = none
    · rw [stop] at tr
      have time := tr.halt_length (paired_exact I)
      omega
    exact spent stop
  rw [same] at tr
  exact tr.steps

theorem frame_step (I : Input) {j : ℕ} (lt : j < pairedTicks I) :
    Turing.TM2.step (fun l => compile (pairedCode l)) (frameAt I j) =
      some (frameAt I (j+1)) := by
  have next := located_steps I (j := j+1) lt
  rw [Function.iterate_succ_apply', located_steps I lt.le] at next
  exact next

/-- A local certificate with no supplied durations for subroutines,
no assumed cut list and no reference to a successful simulator run. -/
def FullPath (I : Input) (T : ℕ) (y : List Bool) : Prop :=
  frameAt I 0 = cfg (some .header) (slots (encodeInput I) [] [] []) ∧
  (∀ j < T, Turing.TM2.step (fun l => compile (pairedCode l)) (frameAt I j) =
    some (frameAt I (j+1))) ∧
  frameAt I T = cfg none (slots [] [] [] y) ∧
  Turing.TM2.step (fun l => compile (pairedCode l)) (frameAt I T) = none

theorem full_path (I : Input) : FullPath I (pairedTicks I) (encodeCount (count I)) := by
  have first := located_steps I (Nat.zero_le _)
  change some (cfg (some .header) (slots (encodeInput I) [] [] [])) = some (frameAt I 0) at first
  have last := located_steps I (le_refl (pairedTicks I))
  rw [(paired_exact I).steps] at last
  have stop := (Option.some.inj last).symm
  refine ⟨(Option.some.inj first).symm, fun _ lt => frame_step I lt, stop, ?_⟩
  rewrite [stop]; rfl

/-- Specialize the entire path, including every step of the long
middle. Only the scalar endpoint is reduced in this proof. -/
theorem full_path_zero :
    FullPath (Points.antichain 0) 54806021878359603266699481585837885 (encodeCount 1) := by
  let I := Points.antichain 0
  have h := (emptyCore_iff I).mpr (Points.antichain_cover 0)
  have path := full_path I
  rw [(paired_minimum I).2.mpr rfl, emptyCore_count I h] at path
  exact path

end HasseCounting.Stack.SampleSweep.Segment
