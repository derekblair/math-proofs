import URMHeaderEdgeLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer Linker.Allocation
open Linker.Allocation.Preorder
open Linker.Allocation.Preorder.Endpoints (Pair)
variable {k : ℕ}

/-- Every node consumes two header bits disjoint from the two
endpoint fields. Extra vertex bits are available as slack. -/
theorem edge_fields {d : ℕ} (c : NiceTD (Bus d)) :
    2*c.nodeCount+(Endpoints.stream (endpoints c)).length ≤ (treeBits c).length := by
  induction c <;>
    simp only [treeBits,NiceTD.nodeCount,endpoints,Endpoints.stream,List.flatMap_cons,
      List.flatMap_nil,List.flatMap_append,Endpoints.bits_length,List.length_cons,
      List.length_nil,List.length_append,List.length_ofFn] at * <;> omega

variable {V : Type} [LinearOrder V] [Fintype V]

theorem edge_dimensions (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let ps := pairs (root t td)
    let E := (Endpoints.stream ps).length
    2*td.nodeCount+E+6*(allPairs V).card ≤ (namedInput B td a Q D).length := by
  have h := edge_fields (Allocation.named td)
  rw [Allocation.named_nodes,Endpoints.root_eq t td] at h
  simp only [Allocation.namedInput,List.length_append,Producer.dense_length]
  rw [Nat.mul_comm 6]
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ (by omega))

theorem edgeCharge_eq (N H : ℕ) (ps : List (Pair k)) :
    let E := (Endpoints.stream ps).length
    edgeCharge N H ps = 8*E+2*(N+1)+NodeClock.price N+H*(12*E+3*ps.length+2) := by
  have count : (orientList k ps).value.length = ps.length := by
    induction ps <;> simp_all only [orientList,List.length_nil,List.length_cons]
  have len : (EdgeTape.words (orientList k ps).value).length = (Endpoints.stream ps).length :=
    EdgeTape.batch_length ps
  have gates : (orientList k ps).gates = 6*(Endpoints.stream ps).length := by
    rw [orientList_gates,Endpoints.stream_length]
    ring
  simp only [edgeCharge,edgeFile,EdgeTape.batch,EdgeTape.rowCharge_eq,len,count,gates]
  omega

/-- The row bill fits three times the square of the input size.
This includes the two terminal tests on a row with no edges. -/
theorem edgeCharge_le {N H L K : ℕ} (ps : List (Pair k))
    (fit : 2*N+(Endpoints.stream ps).length+6*H ≤ L) (size : L ≤ K) (sq : L*L ≤ K) :
    edgeCharge N H ps ≤ 17*K+23 := by
  let E := (Endpoints.stream ps).length
  have cnt : ps.length ≤ E := by
    unfold E
    rw [Endpoints.stream_length]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have rows : H*(12*E+3*ps.length+2) ≤ 3*K := by
    by_cases h : H = 0
    · simp [h]
    have step : 12*E+3*ps.length+2 ≤ 18*L := by change 2*N+E+6*H ≤ L at fit; omega
    calc
      _ ≤ H*(18*L) := Nat.mul_le_mul_left _ step
      _ = 3*(6*H*L) := by ring
      _ ≤ 3*K := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right L (show 6*H ≤ L by omega)).trans sq)
  have fee := NodeClock.price_le N
  rw [edgeCharge_eq]
  unfold E at rows
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.edge_fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.edge_dimensions
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.edgeCharge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.edgeCharge_le
