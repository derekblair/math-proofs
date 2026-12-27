import URMStreamTrials

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open KeyBits.Canon Linker.Template CodeGen
variable {β E : Type} [Fintype E] [DecidableEq E] {b q d : ℕ}
    (a : Fin b → Bool) (f : Fin q ≃ E)
    (A : Finset (Summary.Bits.Code (Summary.Bits.Pins a E)))

/-- Read admitted words directly into the trial fold. The counters
on the input already include generation, screening and compact writes. -/
def drive (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value)
    (trial : ↥A → Output β) (step : β → Block b → Block b) : Tally (Block b) :=
  let r := popPassing a f A (trialStep trial step) fit u.value ok ⟨empty b,0⟩ 0 0
  ⟨r.value.value,u.gates+r.value.gates,u.traffic+r.reads,u.control+r.control⟩

theorem drive_eq (fit : Fintype.card (Summary.Bits.Pins a E) < 2^d)
    (u : Tally (List Bool)) (ok : AdmittedTape a f A d u.value)
    (trial : ↥A → Output β) (step : β → Block b → Block b) :
    drive a f A fit u ok trial step =
      let cs := CodeGen.consume a f A fit u ok
      let r := trials trial step cs.value
      ⟨r.value,cs.gates+r.gates,cs.traffic,cs.control⟩ := by
  have witness := ok
  obtain ⟨cs,tail,h⟩ := witness
  simp only [drive,CodeGen.consume,
    popPassing_eq a f A (trialStep trial step) fit cs tail u.value ok h,
    popPassing_eq a f A List.cons fit cs tail u.value ok h,cons_all,trials]

def introduceAt (w n m : ℕ) (x : Fin b) (u : State b) : Tally (Batch b) :=
  let s := u.2.2
  let t := drive s.1 (insertion u.2.1) (Introduce.cells s) (insert_room s) (insertInput s)
    (source_ok s.1 (insertion u.2.1) (Introduce.cells s) (insertTest s) (insertTest_iff s)
      (insert_room s) _ _ (insertInput_eq s (insert_room s)))
    (insertTrial s x) (writeRow w n (m := m) (fun y => (⟨u.1,u.2.1,y⟩,0,1)))
  let out := if s.1 x then empty b else merge (fixed w n (m := m) (u,0,1)) t.value
  ⟨⟨out,introVisits s⟩,t.gates,t.traffic,t.control⟩

theorem introduceAt_eq (w n m : ℕ) (x : Fin b) (u : State b) :
    introduceAt w n m x u = view (seedField w n m) (insertBatch w n m x u) := by
  simp only [introduceAt,drive_eq,trials_map,fixed_cons,insertBatch,insertList]
  by_cases h : u.2.2.1 x = true
  · simp only [if_pos h] <;> rfl
  · simp only [if_neg h] <;> rfl

def joinAt (w n m : ℕ) (u v : State b) : Tally (Batch b) :=
  let s := u.2.2
  let t := v.2.2
  let z := drive s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s v.2.1)
    (joinInput s t)
    (source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
      (join_room s v.2.1) _ _ (joinInput_eq s t (join_room s v.2.1)))
    (joinTrial s t) (acceptedOnly w n (rawFinish 0 (1 : Word m)))
  ⟨⟨z.value,joinVisits s t⟩,z.gates,z.traffic,z.control⟩

theorem joinAt_eq (w n m : ℕ) (u v : State b) :
    joinAt w n m u v = view (seedField w n m) (joinBatch w n m u v) := by
  simp only [joinAt,drive_eq,trials_filter,joinBatch,joinList] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.drive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.introduceAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.joinAt_eq
