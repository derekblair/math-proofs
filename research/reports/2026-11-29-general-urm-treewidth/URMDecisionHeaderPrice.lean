import URMDecisionFrontSpace
import URMHeaderLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Spool.Direct (prefixed)
open Memory.Frame (marks)

/-- The decision input now has a single head for both parameters
and the named bits. Supply four arbitrary free sides, including
the spare, the parity tape and the saved-bank tape. -/
def headerWalk (t B N q m : ℕ) (x : Spool.Direct.Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Header.linked t B N q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*N,r.2.2+(linkedFees z.1+z.2))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem header_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f h u g : List Bool) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let x := Spool.Direct.Header.pack t q xs f
    let w := Spool.Direct.Header.spent t q xs f h u
    let r := through t B td.nodeCount q m (prefixed t xs w) (marks B) k (request v)
    headerWalk t B td.nodeCount q m x h u g (marks B) k (request v) =
      some (r.1,r.2.1+2*td.nodeCount,r.2.2+Spool.Direct.Control.overhead t td+
        Spool.Direct.Header.increase t td) := by
  simp only [headerWalk,Spool.Direct.Header.linked_named valid B a Q D,through,add_assoc]


/-- Each vertex has a diagonal dense record of at least six bits. -/
theorem vertices_six (B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    td.nodeCount+6*Fintype.card V ≤ (Allocation.namedInput B td a Q D).length := by
  have nodes := tree_lower (Allocation.named td)
  rw [Allocation.named_nodes] at nodes
  rw [Allocation.namedInput,List.length_append,Producer.dense_length,Nat.mul_comm 6]
  exact Nat.add_le_add nodes (Nat.mul_le_mul (vertices_lower V) (by omega))

theorem header_price (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j K : ℕ) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := receive t B td.nodeCount q m xs (marks B) k (request v)
    let x := Machine.build t B td.nodeCount q m xs (marks B) k (request v)
    Sieve.run x 0 0 = (.halt y,j,y.receipt.transfer+y.total+
      Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value) →
    xs.length ≤ K → Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ K →
    y.charge (earlier t B td a Q D k v)+j ≤ K →
      ∀ f h u g, ∃ w, headerWalk t B td.nodeCount q m
          (Spool.Direct.Header.pack t q xs f) h u g (marks B) k (request v) =
        some (.halt y,j+2*td.nodeCount,w) ∧ w+(j+2*td.nodeCount) ≤ 479*K+38 := by
  intro m q xs p y x halt size files bill f h u g
  let old := earlier t B td a Q D k v
  let cap := y.charge old+j+compatibilityWork t B td a Q D+directCharge t B td a Q D
  let free := Spool.Direct.Header.spent t q xs f h u
  let r := through t B td.nodeCount q m (prefixed t xs free) (marks B) k (request v)
  have tr := through_named valid B a Q D k v j cap halt le_rfl free
  change r.1 = .halt y ∧ r.2.1 = j ∧ r.2.2+j ≤ cap at tr
  refine ⟨r.2.2+Spool.Direct.Control.overhead t td+Spool.Direct.Header.increase t td,?_,?_⟩
  · exact (header_eq valid B a Q D k v f h u g).trans
      (by change some (r.1,r.2.1+2*td.nodeCount,_) = _; rw [tr.1,tr.2.1])
  have h₁ := compatibility_le valid B a Q D k v
  have h₂ := direct_le valid B a Q D k v
  have h₃ := control_le valid B a Q D k v
  have alloc := allocation_le valid B a Q D k v
  have prep := Spool.Direct.Header.increase_le valid
  have vertices := vertices_six B td a Q D
  have width : vertexLog V ≤ Fintype.card V := Nat.log_le_self _ _
  unfold cap old Account.charge at tr
  unfold Account.charge at bill
  dsimp only [xs] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.header_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.vertices_six
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.header_price
