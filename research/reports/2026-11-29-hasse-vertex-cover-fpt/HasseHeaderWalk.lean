import HasseEntryWalk

/-! Use the same single-pass observer from the encoded input, without
a special path for either controller's interpolation or shortcuts. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem adaptive_steps (I : Input) :
    Trace adaptiveCode (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (count I))) (adaptiveTicks I) := by
  obtain ⟨t, run, _⟩ := adaptiveTrace I
  have price : (adaptiveLiteral I).result.last = t :=
    congrArg Schedule.last (doubling_spec (adaptive_reaches I) (literal_cutoff run)).1
  rw [← adaptive_time I, price]
  exact run

variable {A L : Type} {P : Program Bus (Label L)} {I : Input} {n : ℕ}

def walkHeader (P : Program Bus (Label L)) (I : Input)
    (ok : Replay.Stops P (some .header) (Replay.initial Private (encodeInput I)))
    (f : Replay.Watch Bus (Label L) A) (a : A) :=
  Replay.walk P (Replay.meter f) (0, a) (some .header)
    (Replay.initial Private (encodeInput I)) ok

private theorem start_stops
    (tr : Trace P (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (count I))) n) :
    Replay.Stops P (some .header) (Replay.initial Private (encodeInput I)) := by
  rw [← Replay.initial_eq (K := Private)] at tr
  exact ⟨_, _, tr⟩

def walkPaired (I : Input) (f : PairedWatch A) (a : A) :=
  walkHeader pairedCode I (start_stops (paired_exact I)) f a

def walkAdaptive (I : Input) (f : Replay.Watch Bus (Label adaptiveBody.Lbl) A) (a : A) :=
  walkHeader adaptiveCode I (start_stops (adaptive_steps I)) f a

theorem walk_header
    (tr : Trace P (some .header) (slots (encodeInput I) [] [] [])
      none (slots [] [] [] (encodeCount (count I))) n)
    (f : Replay.Watch Bus (Label L) A) (a : A) :
    let r := walkHeader P I (start_stops tr) f a
    r.1.1 = n ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount (count I)) := by
  have run := tr
  rw [← Replay.initial_eq (K := Private)] at run
  obtain ⟨ticks, halted, stackFile, _⟩ := Replay.metered_steps run f a
  exact ⟨ticks, halted, stackFile⟩

theorem walk_paired (I : Input) (f : PairedWatch A) (a : A) :
    let r := walkPaired I f a
    r.1.1 = pairedTicks I ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount (count I)) :=
  walk_header (paired_exact I) f a

theorem walk_adaptive (I : Input) (f : Replay.Watch Bus (Label adaptiveBody.Lbl) A) (a : A) :
    let r := walkAdaptive I f a
    r.1.1 = adaptiveTicks I ∧ r.2.1 = none ∧
      Replay.store r.2.2 = slots [] [] [] (encodeCount (count I)) :=
  walk_header (adaptive_steps I) f a

end HasseCounting.Stack.SampleSweep.Segment
