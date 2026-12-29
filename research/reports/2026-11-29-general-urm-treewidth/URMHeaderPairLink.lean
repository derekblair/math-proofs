import URMHeaderPairPeak
import URMHeaderLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Linker Linker.Producer Dense
open KeyBits (tag)

/-- Supply the endpoint argument of link from the tape. A done
control and a present result are still required. The result
label is no longer traversed to extract endpoint pairs. -/
def pairedLink (t B N q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ) :=
  let x := start tape h u
  let v := pairedScan t B q m x.1 x.2.1 g
  let y := v.1
  match y.1.pc,y.1.user.current with
  | .done,some _ =>
    let n := Nat.log 2 m+1+B
    let ds := readDense (Nat.log 2 q+1) q n y.1.input
    let k := ds.value.value.length - m
    let out := release y.1.user.archive []
    let z := Handoff.link t N k m v.2.1 ds.value.value out.out
    let r := z.1
    some ((⟨⟨⟨r.previous.1,k,ds.rest,out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.2),y.2+y.1.user.work+y.1.work+x.2.2+v.2.2.2)
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem pairedLink_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := pack t q xs f
    let p := Allocation.Preorder.Endpoints.price (pairs (root t td))
    pairedLink t B td.nodeCount q m x h u g =
      (Header.linked t B td.nodeCount q m x h u g).map (fun z => (z.1,z.2+p)) := by
  intro xs q m x p
  have eq := scan_named valid B a Q D (spent t q xs f h u) g (convert x.val h u).spare
    (convert_eq q (tag t xs) f h u).2.2.1
  dsimp only [x,p,m,q,xs] at eq ⊢
  simp only [pairedLink,Header.linked,start_eq,pairedScan_named,eq,
    Control.dispatch_named valid B a Q D,Control.readyAt,Option.map]

theorem pairedLink_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (spent t q xs f h u)
    let y := production t B td.nodeCount q m x
    pairedLink t B td.nodeCount q m (pack t q xs f) h u g =
      some (y.1,y.2+Control.overhead t td+increase t td+
        Allocation.Preorder.Endpoints.price (pairs (root t td))) := by
  simp only [pairedLink_eq valid B a Q D,linked_named valid B a Q D,Option.map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.pairedLink_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.pairedLink_named
