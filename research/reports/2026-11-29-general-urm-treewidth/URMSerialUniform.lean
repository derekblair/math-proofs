import URMSerialBill

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

/-- Counts the serial block alternatives, field filter and the
decision tapes on top of the shared guarded session. Ordered port
interfaces and the extents of the outer loops are still supplied. -/
theorem uniform_serial :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, old + invoice x n p.guard p.program.value selector (Pulse.cost m) (downFee m)
        (fun z => z.unrank i) ≤ upper) ∧
      (∀ M, old + invoice x n p.guard p.program.value selector (Pulse.cost m+4*m) (upFee m)
        (fun z => z.rank M) ≤ upper) := by
  obtain ⟨k,h⟩ := Pulse.uniform_session
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  intro m n p x old upper
  obtain ⟨down,up⟩ := walk_lower n p.guard p.program.value selector
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have room := Spool.amplify k t _ two
  constructor
  · intro i
    have paid := invoice_le x n p.guard p.program.value selector (Pulse.cost m) (downFee m)
      (fun z => z.unrank i) (down i)
    have prev : old + Pulse.sessionBill x n p.guard p.program.value selector (Pulse.cost m)
        (fun z => z.unrank i) ≤ ceiling k t ((Allocation.namedInput B td a Q D).length+B+2) :=
      lo i
    exact le_trans (by omega) room
  · intro M
    have paid := invoice_le x n p.guard p.program.value selector (Pulse.cost m+4*m) (upFee m)
      (fun z => z.rank M) (up M)
    have prev : old + Pulse.sessionBill x n p.guard p.program.value selector (Pulse.cost m+4*m)
        (fun z => z.rank M) ≤ ceiling k t ((Allocation.namedInput B td a Q D).length+B+2) :=
      hi M
    exact le_trans (by omega) room

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.uniform_serial
