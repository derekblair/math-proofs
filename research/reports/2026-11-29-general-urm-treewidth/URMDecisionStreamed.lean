import URMDecisionHeader
import URMHeaderEdgePrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)

/-- An edge tape, one empty scratch tape and a tally replace
both the supplied node count and the endpoint list. -/
def streamedWalk (t B q m : ℕ) (x : Spool.Direct.Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Header.streamedLink t B q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*z.2.1,r.2.2+(linkedFees z.1+z.2.2))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem streamed_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f h u g : List Bool) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let x := Spool.Direct.Header.pack t q xs f
    let p := Spool.Direct.Header.edgeCharge td.nodeCount (allPairs V).card
      (Producer.pairs (Producer.root t td))
    streamedWalk t B q m x h u g (marks B) k (request v) =
      (headerWalk t B td.nodeCount q m x h u g (marks B) k (request v)).map
        (fun z => (z.1,z.2.1,z.2.2+p)) := by
  simp only [streamedWalk,headerWalk,Spool.Direct.Header.streamedLink_named valid B a Q D,
    Spool.Direct.Header.linked_named valid B a Q D,Option.map,add_assoc]

theorem square_le (d t L B : ℕ) (hd : 2 ≤ d) :
    L*L ≤ ceiling d t (L+B+2) := by
  have le : L ≤ L+B+2 := by omega
  have sq : L*L ≤ (L+B+2)^2 := by rw [pow_two]; exact Nat.mul_le_mul le le
  have two := Nat.pow_le_pow_right (show 0 < L+B+2 by omega) hd
  unfold ceiling
  exact (sq.trans two).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) _))

/-- Keep the full three-tape count and read register, both
edge tapes, a word register and one accumulated hit bit. -/
def streamRoom (N q E : ℕ) :=
  Spool.Direct.Header.NodeClock.room N + 2*E + 2*(Nat.log 2 q+1) + 1

theorem streamRoom_le (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let ps := Producer.pairs (Producer.root t td)
    let E := (Allocation.Preorder.Endpoints.stream ps).length
    streamRoom td.nodeCount (Fintype.card V) E ≤ 4*xs.length+7 := by
  have h := Spool.Direct.Header.edge_dimensions t B td a Q D
  have p := Spool.Direct.Header.NodeClock.room_le td.nodeCount
  have q := Nat.log_le_self 2 (Fintype.card V)
  have diag := vertices_lower V
  simp only [streamRoom]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.streamed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.square_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.streamRoom_le
