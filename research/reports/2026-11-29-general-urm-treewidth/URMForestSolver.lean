import URMForestFramePrepare

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth URMUnrank Dense Assembly Sequential Routing Linker

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- On a reference input preserve both the unread suffix and the
entire linked result. -/
theorem rest_eq (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (tail : List Bool) :
    (framedRead t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D ++ tail)).value.result.rest = tail := by
  simp only [framedRead_eq _ _ _ _ _ _ (named_nodes valid B a Q D tail),wordRead_eq,Forest.read_eq]
  exact Allocation.rest_eq valid B a Q D tail

/-- Apply the solver and index laws with the Boolean forest circuit
in each trial and word readers for child scans, raw pops, insertion
probes and description payloads. Bit stacks drive all payload and
action lists, and a two-bit return stack drives the traversal. -/
theorem scan_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (framedPrepare t B td a Q D).value.result.value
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
  simpa only [framedPrepare_eq valid] using Allocation.named_solver valid B a hw Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rest_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scan_solver
