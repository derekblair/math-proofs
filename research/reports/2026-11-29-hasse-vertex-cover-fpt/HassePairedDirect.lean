import HassePairedFocus

/-! A clock-free continuation issuing just one instruction per callback.
The log and its remaining length occur only in proofs. The live program
counter alone decides whether to continue. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {A : Type}

private theorem one_less {I : Input} {l : Label pairedBody.Lbl} {v : File Bus} {a : Tally}
    (h : Aligned I ⟨some l,v,a⟩) :
    (pairedLog I).length - ((expose pairedCode l v).commit a).acc.steps <
      (pairedLog I).length - a.steps := by
  have lt : a.steps < (pairedLog I).length :=
    lt_of_le_of_ne h.le (fun eq => by cases h.halt_iff.mpr eq)
  rw [Shot.time]
  omega

def directRest (I : Input) (see : A → PairedShot → A) :
    (s : Active) → Aligned I s → A → Active × A
  | ⟨none,v,a⟩, _, b => (⟨none,v,a⟩,b)
  | ⟨some l,v,a⟩, h, b =>
    let x := expose pairedCode l v
    directRest I see (x.commit a) h.expose.1 (see b x)
termination_by s _ _ => (pairedLog I).length - s.acc.steps
decreasing_by exact one_less h

theorem direct_rest_eq (I : Input) (see : A → PairedShot → A)
    (s : Active) (h : Aligned I s) (b : A) (fuel : ℕ)
    (halt : (direct pairedCode see fuel s b).1.pc = none) :
    directRest I see s h b = direct pairedCode see fuel s b := by
  induction fuel generalizing s b with
  | zero =>
    obtain ⟨j,v,a⟩ := s
    change j = none at halt
    subst j
    rw [directRest,direct]
  | succ n ih =>
    obtain ⟨j,v,a⟩ := s
    cases j with
    | none => rw [directRest,direct]
    | some l =>
      let x := expose pairedCode l v
      rw [directRest,direct]
      exact ih (s := x.commit a) (b := see b x) h.expose.1 halt

/-- Start from any reached checkpoint, including a cut inside a row.
The tally persists across the cut. Only the remaining edges reach see. -/
theorem direct_rest (I : Input) (s : Active) (h : Aligned I s)
    (see : A → PairedShot → A) (f : A → PairedEdge → A)
    (agree : ∀ b l v, see b (expose pairedCode l v) = f b (expose pairedCode l v).edge)
    (b : A) :
    let r := directRest I see s h b
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.1.acc.steps = pairedTicks I ∧
      (∀ z, r.1.acc.hits z = ((allCodes I).filter (· == z)).length) ∧
      r.2 = ((pairedLog I).drop s.acc.steps).foldl f b := by
  obtain ⟨ok,time,out⟩ := h.direct see f agree (pairedLog I).length b
  have halt := ok.halt_iff.mpr (time.trans (min_eq_right (Nat.le_add_left _ _)))
  obtain ⟨last,duration,hits⟩ := ok.counts.done halt
  have enough : ((pairedLog I).drop s.acc.steps).length ≤ (pairedLog I).length := by
    rw [List.length_drop]
    exact Nat.sub_le _ _
  rw [List.take_of_length_le enough] at out
  dsimp only
  rw [direct_rest_eq I see s h b (pairedLog I).length halt]
  exact ⟨halt,last,duration.trans (capture_all I).2,hits,out⟩

def directAll (I : Input) (see : A → PairedShot → A) (b : A) :=
  directRest I see (origin I) (aligned_start I) b

/-- Observers can examine private storage on both sides of every step.
This equality covers the whole single-step walk for every input. -/
theorem direct_all (I : Input) (f : PairedWatch A) (b : A) :
    let r := directAll I (fun a x => f a x.edge.1 x.edge.2) b
    r.1.pc = none ∧ memory r.1.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.1.acc.steps = pairedTicks I ∧ r.2 = (walkPaired I f b).1.2 := by
  obtain ⟨halt,last,time,_,out⟩ := direct_rest I (origin I) (aligned_start I)
    (fun a x => f a x.edge.1 x.edge.2) (fun a e => f a e.1 e.2) (by intros; rfl) b
  rw [show (origin I).acc.steps = 0 from rfl,List.drop_zero,paired_log_fold I f b] at out
  exact ⟨halt,last,time,out⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
