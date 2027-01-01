import URMIndexInput
import URMJobUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open URMTreewidth KeyBits Linker Linker.Allocation.Growth

/-- Move the square of the node and word factors into the
polynomial. The two attempt factors are the existing allowance. -/
def scale (p : Dims) := JobTape.multiplier p * p.N

def allowance (p : Dims) :=
  15*(scale p*scale p)*p.factor + ((11*keyWidth p.b+4)+7*scale p*2^p.A)

theorem allowance_measured : MeasuredCost allowance := by
  have q : PolyCost scale := JobTape.multiplier_poly.times nodesPoly
  have sq := ((Allocation.Growth.fixed 15).times (q.times q)).twice
  have key := (((Allocation.Growth.fixed 11).times keyPoly).add (Allocation.Growth.fixed 4)).lift
  exact sq.add (key.add (((Allocation.Growth.fixed 7).times q).once))

theorem allowance_eq (p : Dims) :
    let j := JobTape.multiplier p * (p.N * 2^p.A)
    allowance p = 15*j^2 + (11*keyWidth p.b+4+7*j) := by
  simp only [allowance,scale,Dims.factor,pow_add]
  ring

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem access_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let z := named t B td a Q D
    z.tables+z.terminal ≤ allowance (dims t B td) := by
  obtain ⟨tables,terminal⟩ := named_bounds valid B a Q D
  rw [named_jobs] at tables terminal
  have cap := JobTape.jobs_bound valid B a Q D
  rw [allowance_eq]
  exact Nat.add_le_add (tables.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)))
    (terminal.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 cap) _))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.allowance_measured
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.allowance_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.access_le
