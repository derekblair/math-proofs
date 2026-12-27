import URMProducerInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open URMTreewidth URMUnrank Dense Assembly Sequential Routing Template

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem prepare_spec (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := produceGroups n m (root t td)
    let s := (Template.tape (source t B td)).length
    prepareInput t B td a Q D =
      ⟨⟨linked t B td a Q D,(outside td.introEdges).card,
        p.gates+Fintype.card V * (5*(vertexLog V+1)),s+s,p.visits⟩,
        [],(input t B td a Q D).length⟩ := by
  have eq := run_spec t B td a Q D []
  rw [List.append_nil] at eq
  exact eq

/-- Apply the guarded solver to the streams and guard length obtained
from the outline and untagged input records alone. -/
theorem input_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (prepareInput t B td a Q D).value
    let x := p.program.value
    let y := (Dense.answer n p.guard x).out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∀ k : Option ℕ, Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) (walk n p.guard x (sizeBits m k)).project
          (fiber (bySize (uniqueAt G a u) k) Q D)) := by
  simpa only [prepare_spec] using linked_solver valid B a hw Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.prepare_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.input_solver
