import URMHeaderEdgePrice
import URMReverseBankLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer
open Linker.Allocation.Preorder
open KeyBits (tag)

/-- Only the dense suffix, captured bits, orientation meter and
archive cross into the bank linker. On the named domain the
dense head is exhausted. No trailing-file interface is claimed. -/
def bankLink (t B q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ × ℕ) :=
  let x := start tape h u
  let v := edgeScan t B q m x.1 x.2.1 g
  let y := v.1
  match y.1.pc,y.1.user.current with
  | .done,some _ =>
    let n := Nat.log 2 m+1+B
    let out := release y.1.user.archive []
    let z := EdgeTape.ReverseBank.link (Nat.log 2 q) q t v.2.nodes n m v.2.source v.2.gates
      ⟨y.1.input,[]⟩ out.out
    let r := z.1.1
    some ((⟨⟨⟨r.previous.1,z.2.1,[],out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.1.2),v.2.nodes,
      y.2+y.1.user.work+y.1.work+x.2.2+(v.2.paid+z.2.2))
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def bankCharge (t B : ℕ) (td : NiceTD V) :=
  let m := td.introEdges.card
  let H := (allPairs V).card
  edgeCharge td.nodeCount H (pairs (root t td)) +
    EdgeTape.ReverseBank.extra (vertexLog V) (Fintype.card V) (Nat.log 2 m+1+B) m H

theorem bankLink_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := pack t q xs f
    bankLink t B q m x h u g =
      (Header.linked t B td.nodeCount q m x h u g).map
        (fun z => (z.1,td.nodeCount,z.2+bankCharge t B td)) := by
  intro xs q m x
  have eq := scan_named valid B a Q D (spent t q xs f h u) g (convert x.val h u).spare
    (convert_eq q (tag t xs) f h u).2.2.1
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  have ds := read_dense (Nat.log 2 td.introEdges.card+1+B) a Q D []
  rw [List.append_nil] at ds
  have len := (EdgeTape.ReverseBank.input_columns (Nat.log 2 td.introEdges.card+1+B) a Q D).2.2
  dsimp only [x,m,q,xs] at eq ⊢
  simp only [bankLink,Header.linked,start_eq,edgeScan_named,eq,
    Control.dispatch_named valid B a Q D,Control.readyAt,Option.map,bankCharge,edgeCharge,edgeFile,
    d,EdgeTape.ReverseBank.link_named,ds,len]
  <;> simp only [add_assoc]

theorem bankLink_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (spent t q xs f h u)
    let y := production t B td.nodeCount q m x
    bankLink t B q m (pack t q xs f) h u g =
      some (y.1,td.nodeCount,y.2+Control.overhead t td+increase t td+bankCharge t B td) := by
  simp only [bankLink_eq valid B a Q D,linked_named valid B a Q D,Option.map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.bankLink_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.bankLink_named
