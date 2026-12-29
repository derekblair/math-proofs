import URMDecisionHeaderDegree
import URMHeaderPairLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)

/-- The decoder feeds the linker before the interpreter starts.
Count the endpoint transfer even on a rejected probe. -/
def pairedWalk (t B N q m : ℕ) (x : Spool.Direct.Header.Tape t q)
    (h u g bs : List Bool) (k : Bus (m+1)) (a : Request) :
    Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Header.pairedLink t B N q m x h u g with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*N,r.2.2+(linkedFees z.1+z.2))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem paired_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f h u g : List Bool) :
    let m := td.introEdges.card
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    let x := Spool.Direct.Header.pack t q xs f
    let p := (Spool.Direct.Header.record t B q m xs f h u g).2.2
    pairedWalk t B td.nodeCount q m x h u g (marks B) k (request v) =
      (headerWalk t B td.nodeCount q m x h u g (marks B) k (request v)).map
        (fun z => (z.1,z.2.1,z.2.2+p)) := by
  simp only [pairedWalk,headerWalk,Spool.Direct.Header.pairedLink_named valid B a Q D,
    Spool.Direct.Header.linked_named valid B a Q D,Spool.Direct.Header.record_named,
    Option.map,add_assoc]

theorem recorded (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let z := Spool.Direct.Header.record t B (Fintype.card V) td.introEdges.card xs f h u g
    let e := (Allocation.Preorder.Endpoints.stream z.1).length
    Allocation.Preorder.Endpoints.Route e z.2.1 z.2.2 ∧ e ≤ xs.length ∧ z.2.2 ≤ 6*xs.length+1 := by
  simp only [Spool.Direct.Header.record_named]
  exact ⟨Allocation.Preorder.Endpoints.route_eq _,
    Allocation.Preorder.Endpoints.storage_price t B td a Q D⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.paired_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.recorded
