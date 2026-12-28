import URMExtentPrice
import URMExtentSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth
variable {m : ℕ} {α : Type}

theorem add_clock {k t L a b : ℕ} (two : 2 ≤ L)
    (x : Allocation.Run m) (n g : ℕ) (s : Dense.Streams m) (selector : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α)
    (same : s = x.result.value.program.value) (len : s.tape.length = Routing.tapeBits n m s.steps)
    (old : a+(b+invoice x n g s selector marker move select) ≤ ceiling k t L) :
    increment n g s+(a+(b+invoice x n g s selector marker move select)) ≤
      ceiling (k+5+5) t L := by
  have e := increment_le x n g s selector marker move select same len
  have h := Spool.amplify k t L two
  have i := Spool.amplify (k+5) t L two
  omega

/-- One recovery only, followed by the returned unary clock on
every conditioned probe. Both walks include all frame charges. -/
theorem uniform_extent :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let clock := increment n p.guard p.program.value
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, clock + (added + (old + invoice x n p.guard p.program.value selector (Pulse.cost m)
        (downFee m) (fun z => z.unrank i))) ≤ upper) ∧
      (∀ M, clock + (added + (old + invoice x n p.guard p.program.value selector (Pulse.cost m+4*m)
        (upFee m) (fun z => z.rank M))) ≤ upper) := by
  obtain ⟨k,h⟩ := Memory.Frame.uniform_frames
  refine ⟨k+5+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  intro m n p x old added clock upper
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have same : p.program.value = x.result.value.program.value :=
    congrArg Output.value (named_program valid B a Q D)
  have len : p.program.value.tape.length = Routing.tapeBits n m p.program.value.steps :=
    named_length valid B a Q D
  exact ⟨fun i => add_clock (k:=k) (t:=t) (a:=added) (b:=old) two x n p.guard p.program.value selector (Pulse.cost m) (downFee m)
      (fun z => z.unrank i) same len (lo i),
    fun M => add_clock (k:=k) (t:=t) (a:=added) (b:=old) two x n p.guard p.program.value selector (Pulse.cost m+4*m) (upFee m)
      (fun z => z.rank M) same len (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.add_clock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.uniform_extent
