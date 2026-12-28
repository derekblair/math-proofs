import URMRawInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

open URMTreewidth Forest.Stream Dense Assembly URMUnrank Linker
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- One answer word for either request. On a live instance both
index results are the exact lists representing the inverse maps. -/
theorem raw_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) (k : Option ℕ) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m+1+B
    let ask := fun v : Question m => (receiveBits t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) (sizeBits m k) (request v)).answer
    ∃ y : Cell n m,
      (∀ v, (ask v).cell = record (cellLayout n m) y) ∧
      (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
      (y.live = true →
        let u := score n y.data.objective
        (uniqueAt G a u).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ u) ∧
        (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
          ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
        ∃ z : Maps m, (∀ v, (ask v).value = some (project z v)) ∧
          (Q ⊆ E → D ⊆ E →
            InverseOn (numbering E) z.project (fiber (bySize (uniqueAt G a u) k) Q D))) := by
  intro E m n ask
  let p := (Handoff.named t B td a Q D).1.previous.result
  let s := Pulse.session n p.guard p.program.value (sizeBits m k)
  have sent (v : Question m) : ask v =
      Raw.view s v (Ribbon.price B n p.guard p.program.value) :=
    congrArg Receipt.answer (receive_eq valid B a Q D (sizeBits m k) v)
  obtain ⟨no,yes⟩ := Pulse.session_solver valid B a hw Q D k
  refine ⟨s.answer.out.value,fun v => ?_,no,fun live => ?_⟩
  · rw [sent] <;> rfl
  · obtain ⟨ok,best,counts,z,seen,inv⟩ := yes live
    change s.maps = some z at seen
    refine ⟨ok,best,counts,z,fun v => ?_,inv⟩
    rw [sent,Raw.view,seen] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.raw_solver
