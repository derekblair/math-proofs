import URMWidthCalls
import URMCounterTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open URMTreewidth Linker Linker.Producer Linker.Allocation.Growth
variable {b : ℕ}

def limit (b N : ℕ) := 7*N*budget b * 2^(attemptBits b+attemptBits b)

theorem tree_le (m : ℕ) (t : Tree b) :
    calls m t * cost b ≤ limit b (total (fun _ => 1) t) := by
  exact (Nat.mul_le_mul (calls_le m t) (cost_le b)).trans (le_of_eq (by unfold limit; ring))

theorem allowance_poly {w n : Dims → ℕ} (a : PolyCost w) (c : PolyCost n) :
    PolyCost (fun p => allowance (w p) (n p)) :=
  ((Allocation.Growth.fixed 2).times (c.add (Allocation.Growth.fixed 1))).add
    (a.times (((Allocation.Growth.fixed 5).times c).add (Allocation.Growth.fixed 7)))

theorem limit_measured : MeasuredCost (fun p => limit p.b p.N) := by
  have h := keyPoly.log.add (Allocation.Growth.fixed 1)
  have d := (((Allocation.Growth.fixed 7).times slotsPoly).add
    (Allocation.Growth.fixed 1)).log.add (Allocation.Growth.fixed 1)
  have x := allowance_poly h (slotsPoly.times ((Allocation.Growth.fixed 2).add d))
  have y := allowance_poly h ((Allocation.Growth.fixed 1).add ((Allocation.Growth.fixed 3).times d))
  exact (((Allocation.Growth.fixed 7).times nodesPoly).times (x.add y)).twice

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def price (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let tree := decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) (Allocation.namedInput B td a Q D)
  calls td.introEdges.card tree * cost (t+1)

theorem price_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    price t B td a Q D ≤ limit (t+1) td.nodeCount := by
  rw [← decoded_nodes valid B a Q D]
  exact tree_le _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.tree_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.allowance_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.limit_measured
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.price_le
