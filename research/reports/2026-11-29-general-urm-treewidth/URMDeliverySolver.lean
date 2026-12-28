import URMDeliveryRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open URMTreewidth Routing Dense Assembly URMUnrank Linker
open Memory.Frame (marks)
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem delivery_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) (k : Option ℕ) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let z := (receive t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) (sizeBits m k)).result.value
    let y := z.answer.out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∃ v, z.maps = some v ∧ (Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) v.project (fiber (bySize (uniqueAt G a u) k) Q D))) := by
  simpa only [receive_named] using ribbon_solver valid B a hw Q D k

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.delivery_solver
