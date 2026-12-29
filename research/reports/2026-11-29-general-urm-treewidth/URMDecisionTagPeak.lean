import URMDecisionTags

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Memory.Frame (marks)
open Linker.Allocation.Preorder
open Spool.Direct

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}
open EdgeTape.TagClock (Joint Attains high)

/-- The tag trace is obtained from the actual supply output. Only
the specification of the captured codes uses the slotted tree. -/
def TagPeak (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (w : Returns.Head) : Prop :=
  let q := Fintype.card V
  let v := vertexLog V+1
  let m := td.introEdges.card
  let H := (allPairs V).card
  let n := Nat.log 2 m+1+B
  let ps := Producer.pairs (Producer.root t td)
  let E := (Endpoints.stream ps).length
  let ts := (EdgeTape.TagClock.supply v w).2.1.reverse
  let ds := Producer.denseBits n a Q D
  let es := (orientList (vertexLog V) ps).value
  let p := EdgeTape.ReverseBank.width n
  let z := high v td.nodeCount H (H*(v+v)) (H*p) E
  EdgeTape.TagClock.Loaded v q w ∧
    (∀ old, Attains (Joint (w := v+vertexLog V) v td.nodeCount H ts ds old es) (z+old.length)) ∧
    z+10*v+(v+v+p)+2*EdgeTape.ReverseBank.area (v+v) n m (H-m) ≤
      streamRoom td.nodeCount q E + tagRoom B td

theorem tag_peak (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u : List Bool) :
    let q := Fintype.card V
    let xs := Allocation.namedInput B td a Q D
    TagPeak t B td a Q D (Header.start (Header.pack t q xs f) h u).2.1 := by
  intro q xs
  let w := (Header.start (Header.pack t q xs f) h u).2.1
  let v := vertexLog V+1
  let n := Nat.log 2 td.introEdges.card+1+B
  let ps := Producer.pairs (Producer.root t td)
  let H := (allPairs V).card
  let ts := (EdgeTape.TagClock.supply v w).2.1.reverse
  let ds := Producer.denseBits n a Q D
  have hw : EdgeTape.TagClock.Loaded v q w := Header.loaded_word t q xs f h u
  have tags : ts.length = H*(v+v) := by
    unfold ts
    rw [List.length_reverse,hw.2.2.2.2.2.1]
    unfold q
    rw [EdgeTape.TagClock.count_named V]
  have data : ds.length = H*EdgeTape.ReverseBank.width n := by
    obtain ⟨_,bits,len⟩ := EdgeTape.ReverseBank.input_columns n a Q D
    have e := (EdgeTape.ReverseBank.lengths (inputRows (edgeCode V) n a Q D)).2
    rw [bits,len] at e
    exact e
  have col : (EdgeTape.words (orientList (vertexLog V) ps).value).length =
      (Endpoints.stream ps).length := EdgeTape.batch_length ps
  refine ⟨hw,?_,?_⟩
  · intro old
    have z := EdgeTape.TagClock.joint_max (w := v+vertexLog V) v td.nodeCount H ts ds old
      (orientList (vertexLog V) ps).value (by unfold v; omega)
    rw [tags,data,col] at z
    exact z
  · have z := EdgeTape.TagClock.high_le v n td.introEdges.card (H-td.introEdges.card) H
      td.nodeCount (Endpoints.stream ps).length
    apply z.trans
    exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 1)) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tag_peak
