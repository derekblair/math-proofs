import URMExtentSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open URMTreewidth Routing Dense Forest Forest.Stream Linker
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem named_program (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    (Handoff.named t B td a Q D).1.previous.result.program =
      (framedPrepare t B td a Q D).value.result.value.program := by
  rw [Handoff.named_eq,Fused.named_eq,Attach.named_eq,IndexTape.named_previous,
    (OperandTape.named_spec valid B a Q D).1]
  <;> exact (Spool.fromNamed_spec valid B a Q D).1

theorem named_length (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let x := (Handoff.named t B td a Q D).1.previous.result.program.value
    x.tape.length = tapeBits n m x.steps := by
  simp only [named_program valid,framedPrepare_eq valid,Allocation.prepare_eq valid,
    Producer.prepare_spec,linked_value,Dense.expected,Sequential.program_eq,List.length_ofFn]

theorem named_launch (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    launch n p.guard (Memory.Frame.marks n) (Memory.Frame.marks m)
      x.tape x.input x.force x.permit k = Serial.session n p.guard x k := by
  intro m n p x
  exact launch_eq n p.guard x k (named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.named_program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.named_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.named_launch
