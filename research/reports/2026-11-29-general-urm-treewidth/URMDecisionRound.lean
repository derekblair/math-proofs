import URMDecisionShift
import URMDecisionIndex
import URMSieveProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {n m : ℕ}

/-- The renewed timer goes back into the supply before the probe.
The probe adds to the file and port counters, while marker access
and the five forks of the mask stage go on the third counter. -/
def detail (c : Context) (s q d : List Bool) : ((Progress × Bill) × ℕ) × ℕ :=
  let a := advance s c.tapes
  let h := stage a.1.1 q d
  let v := Sieve.probe {c with tapes := a.1.2.2} h.1.required h.1.allowed
  (((⟨h.1,v.1.1,a.1.2.1⟩,v.1.2),a.2+h.2),v.2)

def prepare (c : Context) (s q d : List Bool) := (detail c s q d).1

theorem detail_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (s : List Bool) (q d : Bus m) (long : m ≤ s.length) :
    let c := context w k r t b p
    detail c s (List.ofFn q) (List.ofFn d) =
      ((walkAttempt c s (List.ofFn q) (List.ofFn d),143*m+24),Sieve.perProbe n m r) := by
  have tapes : (context w k r t b p).tapes = ready n m r t b p := rfl
  have fee := advance_work n m r p t b s
  rw [Nat.sub_eq_zero_of_le long,mul_zero,add_zero] at fee
  have same : ({(context w k r t b p) with tapes := ready n m r t b p} : Context) =
      context w k r t b p := rfl
  have sum : 22*m+5+(121*m+19) = 143*m+24 := by omega
  simp only [detail,walkAttempt,tapes,advance_eq,fee,shiftMarker_eq,stage_eq,walkMasks_eq,
    same,required_eq,allowed_eq,Sieve.probe_eq,sum]

theorem prepare_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (s : List Bool) (q d : Bus m) (long : m ≤ s.length) :
    let c := context w k r t b p
    prepare c s (List.ofFn q) (List.ofFn d) =
      (walkAttempt c s (List.ofFn q) (List.ofFn d),143*m+24) :=
  congrArg Prod.fst (detail_eq w k r t b p s q d long)

/-- At the stop the output stays live. The marker, permit mask
and one redundant word are drained on separate heads. -/
def finish (c : Context) (s d unused answer : List Bool) (e : Bill) (p : ℕ) :
    (Walk × Bill) × ℕ :=
  let u := Spindle.drain ⟨s,[]⟩
  let v := Spindle.drain ⟨d,[]⟩
  let w := Spindle.drain ⟨unused,[]⟩
  ((⟨answer,c.tapes.paid,u.1.live⟩,e),p+1+u.2+v.2+w.2)

theorem finish_eq (c : Context) (s d unused answer : List Bool) (e : Bill) (p : ℕ) :
    finish c s d unused answer e p = ((⟨answer,c.tapes.paid,walkDrain s⟩,e),
      p+3*s.length+3*d.length+3*unused.length+4) := by
  have fee (xs : List Bool) := (Spindle.drain_eq ⟨xs,[]⟩).2.1
  simp only [finish,fee,walkDrain]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.detail_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.finish_eq
