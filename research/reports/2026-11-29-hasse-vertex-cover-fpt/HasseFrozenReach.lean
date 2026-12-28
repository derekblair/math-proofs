import HasseFrozenStride
import HasseTandemWidth

/-! A seek from the header yields the actual file expected by the
width guides. The argument never rewrites the input to the checker. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem boot_good (I : Input) : Frozen.Good True 0 .source (boot I) := by
  unfold boot
  apply Frozen.good_cons.mpr
  refine ⟨by simp,⟨?_,fun _ ne => (ne rfl).elim⟩,List.nodup_nil,by simp⟩
  intro x mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨(by decide : 0 < Span.one.val 0),fun _ => rfl⟩

theorem reach_frozen (I : Input) (a b j : ℕ) :
    let v := (reach I a b j).lead.state.stacks
    mapFile (Span.fixAt 0) v = v ∧ (v.map Prod.fst).Nodup ∧
      ∀ k : Bus, k ≠ .source → ∀ n : ℕ, memory v 0 k = unary n →
        read k v = if n = 0 then [] else [(true,⟨(n : ℤ),0⟩)] := by
  let v := (reach I a b j).lead.state.stacks
  have h : Frozen.Good True 0 .source v :=
    Frozen.travel_good (s := origin I) pairedCode pairedMatch a j (boot_good I)
  exact ⟨Frozen.frozen h,h.1,fun k ne _ mem => Frozen.unary_runs (Frozen.tape h k) ne mem⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
