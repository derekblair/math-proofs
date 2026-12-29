import URMEndpointRead
import URMProducerInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
open URMTreewidth Dense
open Forest.Stream.Returns (Head)
variable {b k : ℕ}

/-- Both outputs use the same series of active-bank cycles.
The meter on the right includes the extra writes, record tests,
reads and field decodes. -/
def supplyPairs (r : Bank b (k+1)) (x : Head) (g : List Bool) :=
  let z := capture b (k+1) (load r x g) [] 0
  let y := place (tapes z.device)
  ((y.1,y.2+z.device.traffic),read k (Motion.fresh z.tape) [] z.work)

theorem supplyPairs_eq (c : NiceTD (Bus (k+1))) (r : Bank (b+1) (k+1))
    (tail f g : List Bool) :
    let x : Head := ⟨treeBits c ++ tail,f⟩
    let ps := Dense.endpoints c
    supplyPairs r x g = (supply r x g,ps,⟨[],stream ps⟩,price ps) := by
  simp only [supplyPairs,capture_eq,read_eq,supply]

variable {V : Type} [LinearOrder V] [Fintype V]

theorem named_endpoints (td : NiceTD V) :
    Dense.endpoints (Allocation.named td) = (Dense.endpoints td).map Dense.twoWords := by
  induction td <;> simp_all only [Allocation.named,Dense.endpoints,List.map_nil,
    List.map_cons,List.map_append,Dense.twoWords]

theorem root_eq (t : ℕ) (td : NiceTD V) :
    Dense.endpoints (Allocation.named td) = Producer.pairs (Producer.root t td) := by
  rw [named_endpoints,Producer.root,Producer.pairs_eq]

theorem supplyPairs_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    let x : Head := ⟨namedInput B td a Q D,f⟩
    let r := Allocation.blank (t+1) (vertexLog V+1)
    let ps := Producer.pairs (Producer.root t td)
    supplyPairs r x g = (supply r x g,ps,⟨[],stream ps⟩,price ps) := by
  simp only [namedInput,supplyPairs_eq,root_eq t td]

theorem storage_price (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let ps := Producer.pairs (Producer.root t td)
    let L := (namedInput B td a Q D).length
    (stream ps).length ≤ L ∧ price ps ≤ 6*L+1 := by
  intro ps L
  have h := stream_le (Allocation.named td)
  rw [root_eq t td] at h
  have le : (stream ps).length ≤ L :=
    h.trans (by simp only [L,namedInput,List.length_append]; omega)
  have count : ps.length ≤ (stream ps).length := by
    rw [stream_length]
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold price
  exact ⟨le,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.supplyPairs_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.named_endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.root_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.supplyPairs_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.storage_price
