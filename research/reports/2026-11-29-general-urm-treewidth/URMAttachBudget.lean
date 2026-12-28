import URMAttachInput
import URMIndexUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open URMTreewidth Linker Linker.Allocation.Growth

def allowance (p : Dims) :=
  let W := Returns.argWidth p.w (Selector.addrWidth p.N p.b) p.n p.m
  let desc := p.N * Template.nodeLimit p.b (Template.seedWidth p.w p.n p.m)
  rate W * desc + 8*(JobTape.multiplier p * (p.N * 2^p.A))

/-- No new exponential factor. Operand width multiplies the
description allowance, and the job allowance is used linearly. -/
theorem allowance_measured : MeasuredCost allowance := by
  have word := cellPoly.add
    (((Allocation.Growth.fixed 1).add pairPoly).add ((Allocation.Growth.fixed 1).add addressPoly))
  have scale := (Allocation.Growth.fixed 12).add ((Allocation.Growth.fixed 9).times word)
  have seed := (Allocation.Growth.fixed 2).add
    (pairPoly.add ((weightPoly.add (Allocation.Growth.fixed 1)).add residuePoly))
  have script := nodesPoly.times ((keyPoly.add seed).add (Allocation.Growth.fixed 10)).once
  have jobs := JobTape.multiplier_poly.times nodesPoly.once
  exact (scale.times script).add ((Allocation.Growth.fixed 8).times jobs)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem named_bound (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    (named t B td a Q D).2 ≤ allowance (dims t B td) := by
  have h := read_bound _ _ _ _ _ _ (prepare_nodes valid B a Q D)
  simp only [read_eq,IndexTape.read_jobs] at h
  have len := script_le valid B a Q D []
  rw [List.append_nil] at len
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ len)
    (Nat.mul_le_mul_left 8 (JobTape.jobs_bound valid B a Q D)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.allowance_measured
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.named_bound
