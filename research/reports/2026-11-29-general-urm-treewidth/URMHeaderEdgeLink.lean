import URMHeaderEdgeScan
import URMHeaderLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer
open Linker.Allocation.Preorder
open Linker.Allocation.Preorder.Endpoints (Pair)
open KeyBits (tag)

/-- No node count or list of introduced edges is an argument.
The same count supplies both the address dimension and the
linker's step budget. Return it for the final step account. -/
def streamedLink (t B q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ × ℕ) :=
  let x := start tape h u
  let v := edgeScan t B q m x.1 x.2.1 g
  let y := v.1
  match y.1.pc,y.1.user.current with
  | .done,some _ =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let outsideCount := ds.value.value.length - m
    let out := release y.1.user.archive []
    let z := EdgeTape.link (Nat.log 2 q) t v.2.nodes outsideCount m v.2.source v.2.gates ds.value.value out.out
    let r := z.1.1
    some ((⟨⟨⟨r.previous.1,outsideCount,ds.rest,out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.1.2),v.2.nodes,
      y.2+y.1.user.work+y.1.work+x.2.2+(v.2.paid+z.2))
  | _,_ => none

def edgeCharge {k : ℕ} (N H : ℕ) (ps : List (Pair k)) :=
  (edgeFile N ps).paid + H*EdgeTape.rowCharge (orientList k ps).value

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem read_rows (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    (readDense (vertexLog V+1) (Fintype.card V) n (denseBits n a Q D)).value.value.length =
      (allPairs V).card := by
  have h := read_dense n a Q D []
  rw [List.append_nil] at h
  simp only [h,inputRows,List.length_map,ordered_length]

theorem streamedLink_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := pack t q xs f
    let p := edgeCharge td.nodeCount (allPairs V).card (pairs (root t td))
    streamedLink t B q m x h u g =
      (Header.linked t B td.nodeCount q m x h u g).map (fun z => (z.1,td.nodeCount,z.2+p)) := by
  intro xs q m x p
  have eq := scan_named valid B a Q D (spent t q xs f h u) g (convert x.val h u).spare
    (convert_eq q (tag t xs) f h u).2.2.1
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  dsimp only [x,p,m,q,xs] at eq ⊢
  simp only [streamedLink,Header.linked,start_eq,edgeScan_named,eq,
    Control.dispatch_named valid B a Q D,Control.readyAt,Option.map,edgeCharge,edgeFile,
    d,EdgeTape.link_eq,read_rows]

theorem streamedLink_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (spent t q xs f h u)
    let y := production t B td.nodeCount q m x
    streamedLink t B q m (pack t q xs f) h u g =
      some (y.1,td.nodeCount,y.2+Control.overhead t td+increase t td+
        edgeCharge td.nodeCount (allPairs V).card (pairs (root t td))) := by
  simp only [streamedLink_eq valid B a Q D,linked_named valid B a Q D,Option.map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.read_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.streamedLink_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.streamedLink_named
