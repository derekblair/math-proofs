import URMDecisionSharedPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Linker.Allocation.Preorder
open Spool.Direct
open EdgeTape.TagClock (Attains)
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Keep the old register allowances. Extract the dense source
already charged in files, the adder slack and unused edge scratch. -/
theorem column_identity (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let q := Fintype.card V
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let v := vertexLog V+1
    let H := (allPairs V).card
    let D₀ := (Producer.denseBits n a Q D).length
    let E := (Endpoints.stream (Producer.pairs (Producer.root t td))).length
    Header.bankGrowth v td.nodeCount H (H*(v+v)) D₀ E +
      columnReserve v n m H + D₀ + (v+2) + (if H = 0 then E else 0) =
        streamRoom td.nodeCount q E + tagRoom B td := by
  intro q m n v H D₀ E
  have size : D₀ = H*EdgeTape.ReverseBank.width n := Producer.dense_length n a Q D
  rw [size]
  simp only [Header.bankGrowth,columnReserve,streamRoom,tagRoom,EdgeTape.TagClock.resident,
    EdgeTape.TagClock.reserve,q,v,m,n,H,vertexLog]
  split <;> omega

def sharedSpace (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) :=
  let m := td.introEdges.card
  let v := vertexLog V+1
  sharedPeak t B td a Q D f h u g + Allocation.Preorder.registers (t+1) v +
    columnReserve v (Nat.log 2 m+1+B) m (allPairs V).card

/-- The input free side occurs only once. The diagonal records
suffice to absorb the vertex term in the setup estimate. -/
theorem shared_space (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) (K : ℕ) :
    let xs := Allocation.namedInput B td a Q D
    xs.length+(t+1) ≤ K → Allocation.overheadCost t td ≤ K →
    Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K →
    tagRoom B td ≤ 2*K →
    sharedSpace t B td a Q D f h u g ≤ 10*K+13+f.length+h.length+u.length+g.length := by
  intro xs size alloc files mem
  let n := Nat.log 2 td.introEdges.card+1+B
  have diag : 6*Fintype.card V ≤ (Producer.denseBits n a Q D).length := by
    rw [Producer.dense_length]
    refine (Nat.mul_le_mul_left 6 (vertices_lower V)).trans ?_
    rw [Nat.mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  have start := Header.files_le valid B a Q D f h u g td.nodeCount
    (2*(Producer.outlineBits (Producer.root t td)).length+1)
  have endCap := column_identity t B td a Q D
  have edge := streamRoom_le t B td a Q D
  dsimp only [sharedSpace,sharedPeak,xs,n] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.column_identity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.shared_space
