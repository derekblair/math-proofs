import URMHeaderHandoff

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer Linker.Allocation
open Linker.Allocation.Preorder
open Returns (Head)
open Sequential.Serial.Ribbon
open KeyBits (tag tag_length)
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def vacantInput (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u : List Bool) :=
  let q := Fintype.card V
  let xs := namedInput B td a Q D
  (treeBits (Allocation.named td)).reverse ++ ((tag t []).reverse ++ spent t q xs f h u)

theorem vacant_length (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u : List Bool) :
    (vacantInput t B td a Q D f h u).length =
      (treeBits (Allocation.named td)).length+(t+1+(Fintype.card V+1+f.length)) := by
  simp only [vacantInput,List.length_append,List.length_reverse,tag_length,
    List.length_nil,add_zero,spent_length]

/-- Compare the physical source leaving the controller to the live
projection in tapeLink, including its actual edge and work fields. -/
def Reused (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) : Prop :=
  let q := Fintype.card V
  let k := vertexLog V
  let m := td.introEdges.card
  let n := Nat.log 2 m+1+B
  let xs := namedInput B td a Q D
  let o := root t td
  let y := outlineBits o
  let ds := denseBits n a Q D
  let f₀ := vacantInput t B td a Q D f h u
  let old := oldSide y f₀
  let r := turned (Allocation.blank (t+1) (k+1)) (source t q xs f h u) g
  let x := start (pack t q xs f) h u
  let v := edgeScan t B q m x.1 x.2.1 g
  let row := v.1.1
  row.input = ds ∧ row.work = Control.charge o+10 ∧
    v.2 = edgeFile td.nodeCount (pairs o) ∧
    r.live = y ++ ds ∧ Motion.Path r (2*y.length) ⟨row.input,old⟩ ∧
    Spindle.cells r = Spindle.cells ⟨ds,old⟩ ∧
    (∀ {α : Type} (ports : Control.Ports α) (z : α), Control.Fine.InputTrace ports o ds r.free z) ∧
    ∀ s, EdgeTape.TagClock.Tapes.link k t v.2.nodes n m (EdgeTape.TagClock.count q-m)
      x.2.1 v.2.source v.2.gates ⟨ds,old⟩ s =
      EdgeTape.TagClock.Tapes.link k t v.2.nodes n m (EdgeTape.TagClock.count q-m)
        x.2.1 v.2.source v.2.gates ⟨row.input,[]⟩ s

theorem reused_named (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (f h u g : List Bool) : Reused t B td a Q D f h u g := by
  delta Reused
  intro q k m n xs o y ds f₀ old r x v row
  have scan := scan_named valid B a Q D (spent t q xs f h u) g (convert (pack t q xs f).val h u).spare
    (convert_eq q (tag t xs) f h u).2.2.1
  have out : row.input = ds ∧ row.work = Control.charge o+10 ∧
      v.2 = edgeFile td.nodeCount (pairs o) := by
    dsimp only [q,xs,m] at scan
    simp only [row,v,x,xs,q,m,start_eq,edgeScan_named,scan,
      Control.dispatch_named valid B a Q D,ds,n,o]
    <;> exact ⟨rfl,rfl,rfl⟩
  have dest : r = ⟨y ++ ds,OperandTape.vacate y.reverse f₀⟩ := by
    simp only [r,source_eq,xs,namedInput,k,turned_eq,translate_root valid,
      y,o,ds,n,m,f₀,vacantInput]
  refine ⟨out.1,out.2.1,out.2.2,?_,?_,?_,?_,?_⟩
  · rw [dest]
  · rw [dest,out.1]
    exact (pass_outline o ds f₀).1
  · rw [dest]
    exact (pass_outline o ds f₀).2.1
  · intro α ports z
    exact Control.Fine.input_trace ports o ds _ z
  · intro s
    rw [out.1]
    exact link_free _ _ _ _ _ _ _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.vacant_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.reused_named
