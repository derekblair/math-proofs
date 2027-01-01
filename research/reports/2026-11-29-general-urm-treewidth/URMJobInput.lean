import URMJobTrace
import URMOperandInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open URMTreewidth Linker Linker.Producer Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V]

def multiplier (p : Dims) := factor p.b p.w (Selector.addrWidth p.N p.b) p.n p.m

theorem multiplier_poly : PolyCost multiplier := by
  have word := cellPoly.add
    (((Allocation.Growth.fixed 1).add pairPoly).add ((Allocation.Growth.fixed 1).add addressPoly))
  have base := (Allocation.Growth.fixed 73).add ((Allocation.Growth.fixed 11).times keyPoly)
  exact (base.add ((Allocation.Growth.fixed 12).times word)).add (Allocation.Growth.fixed 7)

/-- Use the job meter on the released bits. Its state projection
is the traversal used for the program and the waiting operands. -/
def charged (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let o := (readOutline t k N (slotInput t N q xs).1).value
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  fee (t+1) (2*N) (Returns.boot buf (Spool.generate n m o []).out [] [] ⟨[],[]⟩,[])

theorem charged_bound (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let p : Dims := ⟨t,B,N,q,m⟩
    charged t B N q m xs ≤ multiplier p * (N * 2^attemptBits (t+1)) := by
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let o := (readOutline t k N (slotInput t N q xs).1).value
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  exact (fee_release n m N o le buf).le.trans
    ((tree_bound n m o buf).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)))

def jobs (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  charged t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem jobs_bound {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}
    (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    jobs t B td a Q D ≤
      multiplier (dims t B td) * (td.nodeCount * 2^attemptBits (t+1)) :=
  charged_bound _ _ _ _ _ _ (prepare_nodes valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.multiplier_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.charged_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.jobs_bound
