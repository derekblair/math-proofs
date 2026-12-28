import URMPeakNamed
import URMMemoryGrowth

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
open URMTreewidth Linker Linker.Allocation.Growth
open KeyBits Emit.Feed.Peak

/-- Isolate the contribution from arbitrary suffixes. At most
two suffixes are repeated during a nested scan. -/
theorem reserve_eq (b n r : ℕ) :
    reserve b n r = reserve b n 0 + (n+2)*r := by
  unfold reserve residentLimit activeLimit
  ring

theorem rows_bound : MeasuredCost (fun p => states p.b*(keyWidth p.b+1)) := by
  obtain ⟨k,h⟩ := (keyPoly.add (fixed 1)).once
  refine ⟨k,fun p => ?_⟩
  rw [Nat.mul_comm (states p.b)]
  exact (Nat.mul_le_mul_left _ (Assembly.states_attempt_power p.b)).trans (h p)

theorem reserve_bound : MeasuredCost (fun p => reserve p.b p.N 0) := by
  have bits := (((fixed 7).times slotsPoly).add (fixed 1)).log.add (fixed 1)
  have twice := (fixed 2).times slotsPoly
  have rows := (fixed 1).lift.add rows_bound
  have copies := (keyPoly.times keyPoly).add ((fixed 14).times keyPoly)
  have frame : MeasuredCost (fun p => tableLimit p.b) :=
    ((rows.add (fixed 1).lift).add twice.lift).add copies.lift
  have reader : PolyCost (fun p => loadLimit p.b) :=
    (((fixed 7).times (keyPoly.add (fixed 1))).add twice).add ((fixed 4).times bits)
  have active : MeasuredCost (fun p => activeLimit p.b 0) :=
    (twice.lift.add ((fixed 2).times (((fixed 0).lift.add frame).add reader.lift))).add (fixed 1).lift
  exact ((nodesPoly.times (rows.add (fixed 0).lift)).add twice.lift).add active

/-- The same width dependence as the time estimate, even when
every supplied table is held at once. Caller-owned cells are extra. -/
theorem uniform :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
      (a : Input V) (Q D : Finset (Sym2 V)),
      let xs := Allocation.namedInput B td a Q D
      xs.length + reserve (t+1) td.nodeCount 0 ≤ ceiling k t (xs.length+B+2) := by
  obtain ⟨k,bound⟩ := reserve_bound
  refine ⟨k+5+5,?_⟩
  intro V ord fin t B td a Q D xs
  have paid : reserve (t+1) td.nodeCount 0 ≤ ceiling k t (xs.length+B+2) :=
    (bound (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  exact (Nat.add_le_add_right (show xs.length ≤ xs.length+B+2 by omega) _).trans
    (Sequential.Serial.Memory.include_input (by omega) paid)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.reserve_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.rows_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.reserve_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.uniform
