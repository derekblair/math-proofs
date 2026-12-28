import URMDecisionMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

/-- The difference charged by a walk step cannot underflow.
Even an empty probe result still incurs the mark pop. -/
theorem round_grows (v : Station) :
    v.total ≤ (round v).total ∧ v.work+3 ≤ (round v).work := by
  simp only [Station.total,round,Bill.add,Bill.total]
  omega

theorem stop_grows (out : List Bool) (fee : ℕ) (v : Station) :
    v.total ≤ (sealAnswer out fee (stop v)).total ∧
      v.work+1 ≤ (sealAnswer out fee (stop v)).decisions := by
  obtain ⟨path,c,s,q,d,x,e,l⟩ := v
  cases path <;> simp only [stop,finish,sealAnswer,Account.total,Station.total] <;> omega

/-- One transition per marked decision and one stop. All probe
charges are included at the corresponding round, including when
a rank bit is false or an unrank subtraction borrows. -/
theorem walk_trace (out : List Bool) (fee : ℕ) (h : Head) (v : Station) :
    let z := sealAnswer out fee (drive h v)
    ∃ p, Trace (m:=m) (.walk out fee h v) (h.live.length+1) p z ∧
      v.total+p = z.total ∧ v.work+(h.live.length+1) ≤ z.decisions := by
  obtain ⟨xs,f⟩ := h
  induction xs generalizing f v with
  | nil =>
    let z := sealAnswer out fee (stop v)
    obtain ⟨a,b⟩ := stop_grows out fee v
    refine ⟨z.total-v.total,?_,Nat.add_sub_of_le a,b⟩
    exact Trace.tick (x:=Machine.walk (m:=m) out fee ⟨[],f⟩ v)
      (p:=z.total-v.total) (y:=.halt z) rfl (Trace.done z)
  | cons x xs ih =>
    obtain ⟨p,tr,cost,bound⟩ := ih (f:=x::f) (v:=round v)
    obtain ⟨a,b⟩ := round_grows v
    let z := sealAnswer out fee (drive ⟨xs,x::f⟩ (round v))
    refine ⟨(round v).total-v.total+p,Trace.tick (x:=Machine.walk (m:=m) out fee ⟨x::xs,f⟩ v)
      (p:=(round v).total-v.total) (y:=.walk out fee ⟨xs,x::f⟩ (round v)) rfl tr,?_,?_⟩
    · change v.total+((round v).total-v.total+p) = z.total
      rw [← add_assoc,Nat.add_sub_of_le a]
      exact cost
    · change v.work+(xs.length+1+1) ≤ z.decisions
      exact le_trans (by omega : v.work+(xs.length+1+1) ≤ (round v).work+(xs.length+1)) bound

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.round_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.stop_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.walk_trace
