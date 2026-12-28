import URMExtentMeter
import URMExtentUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth
open Memory.Frame (marks)

/-- Add the actual final counter of the chosen walk to the
generated frame work and the retained serial invoice. -/
theorem uniform_metered :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let s := p.program.value
      let z := meter n p.guard (marks n) (marks m) s.tape s.input s.force s.permit selector
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, z.1 i + (added + (old + invoice x n p.guard s selector (Pulse.cost m)
        (downFee m) (fun v => v.unrank i))) ≤ upper) ∧
      (∀ M, z.2 M + (added + (old + invoice x n p.guard s selector (Pulse.cost m+4*m)
        (upFee m) (fun v => v.rank M))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_extent
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  intro m n p x old added s z upper
  have len : s.tape.length = Routing.tapeBits n m s.steps := named_length valid B a Q D
  have paid : z = (fun _ => increment n p.guard s,fun _ => increment n p.guard s) :=
    meter_eq n p.guard s selector len
  rw [paid]
  exact h valid B a Q D selector

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.uniform_metered
