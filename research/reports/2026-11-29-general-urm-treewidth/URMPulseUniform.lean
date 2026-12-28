import URMPulseBill

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open URMTreewidth Forest Forest.Stream Forest.TableTape Linker Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V]

/-- Gather the charges outside Allocation.cost. Parenthesization
keeps the same terms as the two previous directional estimates. -/
def preparation (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let a₀ := Handoff.named t B td a Q D
  let r := a₀.1
  let d := r.previous
  let x := framedPrepare t B td a Q D
  let paid := x.gates+x.traffic+x.control
  let added := Handoff.surcharge t B td a Q D + Fused.price t B td a Q D
  let paths := CounterTape.surcharge t B td a Q D + Dispatch.price t B td a Q D
  WidthBank.price t B td a Q D + (paths + (added + (a₀.2 + ((r.tables+r.terminal) +
    (r.jobs + (d.result.work + (d.work + (paid + x.value.result.value.visits))))))))

/-- One evaluation shared by the guarded answer and either map.
Rejection is charged only for its actual output and the guard,
in addition to construction. The precision and layout are supplied. -/
theorem uniform_session :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := preparation t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, old + sessionBill x n p.guard p.program.value selector (cost m)
        (fun z => z.unrank i) ≤ upper) ∧
      (∀ M, old + sessionBill x n p.guard p.program.value selector (cost m+4*m)
        (fun z => z.rank M) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_pulse
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  have same := HeadTape.guard_eq valid B a Q D
  intro m n p x old upper
  constructor
  · intro i
    have b := bill_le x n p.guard p.program.value selector (cost m) (fun z => z.unrank i) same
    apply (Nat.add_le_add_left b old).trans
    unfold old preparation
    have prev := lo i
    dsimp only [x,p,n,m,upper]
    omega
  · intro M
    have b := bill_le x n p.guard p.program.value selector (cost m+4*m) (fun z => z.rank M) same
    apply (Nat.add_le_add_left b old).trans
    unfold old preparation
    have prev := hi M
    dsimp only [x,p,n,m,upper]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.uniform_session
