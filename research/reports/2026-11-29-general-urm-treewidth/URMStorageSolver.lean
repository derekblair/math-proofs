import URMStorageWalkInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open URMTreewidth Forest.Stream Dense Assembly URMUnrank Linker
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- The storage counter and the mathematical answer belong to
one request. The hypothesis on Q and D applies to the inverse law. -/
theorem storage_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) (k : Option ℕ) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m+1+B
    let ask := fun v : Question m => Storage.receiveBits t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) (sizeBits m k) (request v)
    ∃ y : Cell n m,
      (∀ v, (ask v).1.answer.cell = record (cellLayout n m) y ∧
        covered (ask v).2 (ask v).1.answer.paid) ∧
      (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
      (y.live = true →
        let u := score n y.data.objective
        (uniqueAt G a u).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ u) ∧
        (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
          ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
        ∃ z : Maps m, (∀ v, (ask v).1.answer.value = some (project z v)) ∧
          (Q ⊆ E → D ⊆ E →
            InverseOn (numbering E) z.project (fiber (bySize (uniqueAt G a u) k) Q D))) := by
  intro E m n ask
  obtain ⟨y,out,no,yes⟩ := raw_solver valid B a hw Q D k
  let earlier := fun v : Question m => Raw.receiveBits t B td.nodeCount (Fintype.card V) m
    (Allocation.namedInput B td a Q D) (marks B) (sizeBits m k) (request v)
  have h (v : Question m) :
      (ask v).1 = earlier v ∧ covered (ask v).2 (ask v).1.answer.paid :=
    receive_spec valid B a Q D (sizeBits m k) v
  refine ⟨y,fun v => ⟨?_,(h v).2⟩,no,fun live => ?_⟩
  · rw [(h v).1]
    exact out v
  · obtain ⟨ok,best,counts,z,seen,inv⟩ := yes live
    refine ⟨ok,best,counts,z,fun v => ?_,inv⟩
    rw [(h v).1]
    exact seen v

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.storage_solver
