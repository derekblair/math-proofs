import URMIndexInput
import URMOperandSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open URMTreewidth URMUnrank Dense Assembly Sequential Routing Linker Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Solutions and both indexing maps with the sequential insertion
table and terminal scan. The three work counters are observations. -/
theorem index_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (named t B td a Q D).previous.result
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
  simpa only [named_previous] using OperandTape.tape_solver valid B a hw Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.index_solver
