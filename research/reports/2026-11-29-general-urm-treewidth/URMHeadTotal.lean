import URMHeadSolver
import URMWidthTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open URMTreewidth Forest Forest.Stream Forest.TableTape Linker Linker.Allocation.Growth

/-- A move per guard bit and one branch in addition to the
earlier reads and OR gates. Reserve the full walk even on rejection. -/
def surcharge {m : ℕ} (n g : ℕ) (x : Dense.Streams m) :=
  g+1+charge n m x.steps m

theorem guard_eq {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    (Handoff.named t B td a Q D).1.previous.result.guard =
      (framedPrepare t B td a Q D).value.result.value.guard := by
  rw [Handoff.named_eq,Fused.named_eq,Attach.named_eq,IndexTape.named_previous,
    (OperandTape.named_spec valid B a Q D).1]
  <;> exact (Spool.fromNamed_spec valid B a Q D).2.1

theorem pay {m n g : ℕ} {α : Type} {z : Measured α} {x : Allocation.Run m}
    {s : Dense.Streams m} (same : g = x.result.value.guard)
    (h : charge n m s.steps m ≤ reserve z) :
    surcharge n g s ≤ 12*Allocation.cost x z + 1 := by
  unfold reserve credit at h
  unfold surcharge Allocation.cost Producer.walkBill Linker.bill
  omega

/-- The previous preparation ledger, followed by the new evaluator
including its rewinds, switches and forward decision loops. -/
theorem uniform_head :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let a₀ := Handoff.named t B td a Q D
      let r := a₀.1
      let d := r.previous
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := index n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let added := Handoff.surcharge t B td a Q D + Fused.price t B td a Q D
      let access := r.tables+r.terminal
      let paths := CounterTape.surcharge t B td a Q D + Dispatch.price t B td a Q D
      let more := surcharge n d.result.guard d.result.program.value
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, more + (WidthBank.price t B td a Q D + (paths + (added + (a₀.2 + (access +
        (r.jobs + (d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.unrank i))))))))))) ≤ upper) ∧
      (∀ M, more + (WidthBank.price t B td a Q D + (paths + (added + (a₀.2 + (access +
        (r.jobs + (d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.rank M))))))))))) ≤ upper) := by
  obtain ⟨k,old⟩ := WidthBank.uniform_width
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  let d := (Handoff.named t B td a Q D).1.previous.result
  let n := Nat.log 2 td.introEdges.card + 1 + B
  have same := guard_eq valid B a Q D
  have bounds := index_paid n d.guard d.program.value selector
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have room := Spool.amplify k t _ two
  simp only [index_eq] at bounds ⊢
  constructor
  · intro i
    have h := pay (s := d.program.value) (x := (framedPrepare t B td a Q D).value) same (bounds.1 i)
    dsimp only [d,n] at h
    have a₁ := lo i
    apply le_trans _ room
    omega
  · intro M
    have h := pay (s := d.program.value) (x := (framedPrepare t B td a Q D).value) same (bounds.2 M)
    dsimp only [d,n] at h
    have a₁ := hi M
    apply le_trans _ room
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.guard_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.pay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.uniform_head
