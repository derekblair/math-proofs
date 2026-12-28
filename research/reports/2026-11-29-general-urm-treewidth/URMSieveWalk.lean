import URMSieveEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

/-- Only the tapes used in the probe have shape hypotheses.
The index word and direction may be arbitrary. -/
theorem walk_events (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (out : List Bool) (fee j p : ℕ) (s : List Bool) (q d : Bus m) (e : Bill)
    (l : ℕ) (f x : List Bool) (dir : Path) (long : m ≤ s.length) :
    let c := context w k r t b p
    events (Machine.walk (m:=m) out fee ⟨marks j,f⟩
        ⟨dir,c,s,List.ofFn q,List.ofFn d,x,e,l⟩) =
      List.replicate j (.exclusion (perProbe n m r)) := by
  induction j generalizing p s q d e l f x dir with
  | zero =>
    let v : Station := ⟨dir,context w k r t b p,s,List.ofFn q,List.ofFn d,x,e,l⟩
    let z := sealAnswer out fee (stop v)
    have go : step (Machine.walk (m:=m) out fee ⟨marks 0,f⟩ v) =
        some (z.total-v.total,.halt z) := rfl
    exact (events_step go).trans (by rw [events_halt] <;> rfl)
  | succ j ih =>
    let v : Station := ⟨dir,context w k r t b p,s,List.ofFn q,List.ofFn d,x,e,l⟩
    have go : step (Machine.walk (m:=m) out fee ⟨true::marks j,f⟩ v) =
        some ((round v).total-v.total,.walk out fee ⟨marks j,true::f⟩ (round v)) := rfl
    have price : roundWork v = perProbe n m r :=
      congrArg Prod.snd (detail_eq w k r t b p s q d long)
    have next : m ≤ (Pulse.shift m s).2.length := by
      rw [shifted,List.length_cons]
      omega
    have probe := (walkAttempt_spec w k r t b p s q d).1
    change events (Machine.walk (m:=m) out fee ⟨marks (j+1),f⟩ v) = _
    rw [marks_succ j,events_step go]
    simp only [localEvents,getBit,price,List.singleton_append,List.replicate_succ]
    congr 1
    simp only [v,round,prepare_eq w k r t b p s q d long,probe,attempt_eq,
      commit_eq,commitMasks_eq]
    apply ih (p:=p+probeReserve n m r) (s:=(Pulse.shift m s).2) (f:=true::f)
    exact next

theorem installed_events (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b out : List Bool)
    (p fee : ℕ) (q d : Bus m) (e : Bill) (a : Request) :
    let u := install (marks m) (List.ofFn q) (List.ofFn d) ⟨out,context w k r t b p⟩ e a
    events (Machine.walk (m:=m) out fee u.1 u.2) =
      List.replicate m (.exclusion (perProbe n m r)) := by
  have size := marker_size m
  have long : m ≤ (Pulse.tape m 0).length := by omega
  cases a <;> simp only [install,zeros_eq,start_eq] <;>
    exact walk_events w k r t b out fee m p _ q d e _ _ _ _ long

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.walk_events
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.installed_events
