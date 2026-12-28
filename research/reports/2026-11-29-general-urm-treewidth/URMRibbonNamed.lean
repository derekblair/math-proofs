import URMRibbonSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open URMTreewidth Forest Forest.Stream Linker Routing
open Memory.Frame (marks)
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem input_size (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    p.program.value.input.length = p.guard + bankSize n m := by
  simp only [Extent.named_program valid,HeadTape.guard_eq valid,framedPrepare_eq valid,
    Allocation.prepare_eq valid,Producer.prepare_spec,linked_value,Dense.expected,fullInput,
    List.length_append,List.length_ofFn,frames_length,bankSize]

theorem named_session (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    session n (marks B) x.tape x.input x.force x.permit k =
      ⟨Serial.session n p.guard x k,fun _ => price B n p.guard x,
        fun _ => price B n p.guard x⟩ := by
  intro m n p x
  exact session_eq B p.guard x k (input_size valid B a Q D) (Extent.named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.input_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.named_session
