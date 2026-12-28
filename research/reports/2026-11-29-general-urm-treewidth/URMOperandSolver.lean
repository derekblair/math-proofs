import URMOperandInput
import URMSpoolSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open URMTreewidth URMUnrank Dense Assembly Sequential Routing Linker Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Both the program and the guard come from the measured run with
the physical operand tape. The index maps retain the edge order. -/
theorem tape_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (named t B td a Q D).result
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
  simpa only [(named_spec valid B a Q D).1] using Spool.spool_solver valid B a hw Q D

theorem tape_cost (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    (named t B td a Q D).work ≤
      2*(savedFactor (dims t B td) * (td.nodeCount * 2^attemptBits (t+1))) :=
  (named_spec valid B a Q D).2.trans (Nat.mul_le_mul_left 2 (savedPrepare_bound valid B a Q D))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.tape_solver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.tape_cost
