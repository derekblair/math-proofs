import URMPulseSolver
import URMHeadTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open URMTreewidth Forest Forest.Stream Forest.TableTape Linker Linker.Allocation.Growth

/-- Pay the marker and mask circuits in both directions and the
target tape in the rank direction only. -/
theorem uniform_pulse :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let a₀ := Handoff.named t B td a Q D
      let r := a₀.1
      let d := r.previous
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walkBits n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let added := Handoff.surcharge t B td a Q D + Fused.price t B td a Q D
      let access := r.tables+r.terminal
      let paths := CounterTape.surcharge t B td a Q D + Dispatch.price t B td a Q D
      let more := HeadTape.surcharge n d.result.guard d.result.program.value
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, cost td.introEdges.card + (more + (WidthBank.price t B td a Q D + (paths + (added + (a₀.2 + (access +
        (r.jobs + (d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.unrank i)))))))))))) ≤ upper) ∧
      (∀ M, (cost td.introEdges.card+4*td.introEdges.card) + (more + (WidthBank.price t B td a Q D + (paths + (added + (a₀.2 + (access +
        (r.jobs + (d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.rank M)))))))))))) ≤ upper) := by
  obtain ⟨k,old⟩ := HeadTape.uniform_head
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  let d := (Handoff.named t B td a Q D).1.previous.result
  let n := Nat.log 2 td.introEdges.card + 1 + B
  have h := walkBits_paid n d.guard d.program.value selector
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have room := Spool.amplify k t _ two
  simp only [walkBits_eq,n,d] at h ⊢
  constructor
  · intro i
    have extra := h.1 i
    have bound := lo i
    apply le_trans _ room
    unfold Allocation.cost Producer.walkBill Linker.bill at bound ⊢
    omega
  · intro M
    have extra := h.2 M
    have bound := hi M
    apply le_trans _ room
    unfold Allocation.cost Producer.walkBill Linker.bill at bound ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.uniform_pulse
