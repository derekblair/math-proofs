import URMDecisionTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

theorem check_trace (bs t input force permit k : List Bool) (a : Request) (fee : ℕ) :
    let z := collect fee (run bs t input force permit k a)
    ∃ j, Trace (m:=m) (.check bs t input force permit k a fee) j z.total z ∧
      j ≤ z.decisions+1 := by
  let u := walkScreen bs input force
  cases bad : u.check.bad with
  | true =>
    let p := u.work+rejectWork u.info.exponent.length u.info.edges.length
    let z : Account := ⟨⟨⟨disabled u.info,none,p⟩,fee⟩,⟨p,0⟩,0⟩
    have go : step (Machine.check (m:=m) bs t input force permit k a fee) =
        some (p,.halt z) := by
      unfold u at bad
      simp only [step,bad,if_true] <;> rfl
    unfold u at bad
    simp only [run,bad,if_true]
    exact ⟨1,Trace.tick go (Trace.done z),le_rfl⟩
  | false =>
    let z := walkBoot u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
    let h := install u.info.decisions u.force permit z.1 z.2 a
    have go : step (Machine.check (m:=m) bs t input force permit k a fee) =
        some (h.2.total,.walk z.1.answer fee h.1 h.2) := by
      unfold u at bad
      simp only [step,bad,Bool.false_eq_true,if_false] <;> rfl
    obtain ⟨p,tr,cost,bound⟩ := walk_trace (m:=m) z.1.answer fee h.1 h.2
    have path := Trace.tick go tr
    rw [cost] at path
    unfold u at bad
    simp only [run,bad,Bool.false_eq_true,if_false,install_eq]
    refine ⟨h.1.live.length+1+1,path,Nat.add_le_add_right ?_ 1⟩
    exact (Nat.le_add_left _ h.2.work).trans bound

theorem send_trace (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request) :
    let z := transport bs s k a
    ∃ j, Trace (.send bs s k a) j (z.receipt.transfer+z.total) z ∧ j ≤ z.decisions+2 := by
  let b := Delivery.sendTape bs
  let t := Delivery.sendTape s.tape
  let i := Delivery.sendTape s.input
  let q := sendWord s.force
  let d := sendWord s.permit
  let u := sendWord k
  let fee := b.2+t.2+i.2+q.2+d.2+u.2
  have go : step (Machine.send bs s k a) =
      some (fee,.check b.1 t.1 i.1 q.1 d.1 u.1 a fee) := rfl
  obtain ⟨j,tr,h⟩ := check_trace (m:=m) b.1 t.1 i.1 q.1 d.1 u.1 a fee
  exact ⟨j+1,Trace.tick go tr,Nat.add_le_add_right h 1⟩

open Forest.Stream

/-- No shape or correctness hypothesis is needed to exhibit this
trace. The separate producer account starts at the same input. -/
theorem receive_trace (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) :
    let z := receive t B N q m xs bs k a
    ∃ j, Trace (.build t B N q xs bs k a) j (z.receipt.transfer+z.total) z ∧
      j ≤ z.decisions+3 := by
  let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
  have go : step (Machine.build t B N q xs bs k a) = some (0,.send bs s k a) := rfl
  obtain ⟨j,tr,h⟩ := send_trace bs s k a
  have path := Trace.tick go tr
  rw [zero_add] at path
  exact ⟨j+1,path,Nat.add_le_add_right h 1⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.check_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.send_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.receive_trace
