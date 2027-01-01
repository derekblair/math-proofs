import URMPulseSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open URMTreewidth Dense Routing Assembly URMUnrank Forest.Stream
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem session_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) (k : Option ℕ) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let z := session n p.guard p.program.value (sizeBits m k)
    let y := z.answer.out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∃ v, z.maps = some v ∧ (Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) v.project (fiber (bySize (uniqueAt G a u) k) Q D))) := by
  intro E m n p z y
  have answer : y = (HeadTape.solve n p.guard p.program.value).out.value := by
    simp only [y,z,session_eq]
  obtain ⟨no,yes⟩ := pulse_solver valid B a hw Q D
  rw [answer]
  refine ⟨no,fun live => ?_⟩
  obtain ⟨ok,best,counts,inv⟩ := yes live
  have seen : y.live = true := by rw [answer]; exact live
  exact ⟨ok,best,counts,walkBits n p.guard p.program.value (sizeBits m k),
    session_live n p.guard p.program.value (sizeBits m k) seen,inv k⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.session_solver
