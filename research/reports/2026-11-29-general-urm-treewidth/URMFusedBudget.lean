import URMFusedDelivery
import URMFusedInput
import URMAttachBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open URMTreewidth Linker Linker.Producer Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- This is a charge on the decoded script, with no second pass
in the solver. The read counter supplies a run-time upper bound. -/
def inputDelivery (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let o := (readOutline t k N (slotInput t N q xs).1).value
  delivery (description (Nat.log 2 m + 1 + B) m o)

def price (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  inputDelivery t B td.nodeCount (Fintype.card V) td.introEdges.card
    (Allocation.namedInput B td a Q D)

theorem price_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    price t B td a Q D ≤ 3*Template.readLimit t B td := by
  have len := Attach.script_le valid B a Q D []
  rw [List.append_nil] at len
  unfold price inputDelivery
  apply (delivery_le _).trans
  exact Nat.mul_le_mul_left 3 len

def portLimit (p : Dims) :=
  3*(p.N * Template.nodeLimit p.b (Template.seedWidth p.w p.n p.m))

theorem port_measured : MeasuredCost portLimit := by
  have seed := (Allocation.Growth.fixed 2).add
    (pairPoly.add ((weightPoly.add (Allocation.Growth.fixed 1)).add residuePoly))
  exact (Allocation.Growth.fixed 3).times (nodesPoly.times ((keyPoly.add seed).add (Allocation.Growth.fixed 10)).once)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.price_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.port_measured
