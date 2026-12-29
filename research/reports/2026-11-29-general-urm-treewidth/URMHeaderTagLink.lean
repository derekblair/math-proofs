import URMHeaderBankLink
import URMTagClockLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer
open Linker.Allocation.Preorder
open KeyBits (tag)

/-- The allocator's width fork restores the count head. Pass it
on to the tag reader. Only the fixed widths use the typed q. -/
def tagLink (t B q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ × ℕ) :=
  let x := start tape h u
  let v := edgeScan t B q m x.1 x.2.1 g
  let y := v.1
  match y.1.pc,y.1.user.current with
  | .done,some _ =>
    let n := Nat.log 2 m+1+B
    let out := release y.1.user.archive []
    let z := EdgeTape.TagClock.link (Nat.log 2 q) t v.2.nodes n m (EdgeTape.TagClock.count q-m)
      x.2.1 v.2.source v.2.gates
      ⟨y.1.input,[]⟩ out.out
    let r := z.1.1
    some ((⟨⟨⟨r.previous.1,z.2.1,[],out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.1.2),v.2.nodes,
      y.2+y.1.user.work+y.1.work+x.2.2+(v.2.paid+z.2.2))
  | _,_ => none

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def tagFee (q : ℕ) := EdgeTape.TagClock.excess (Nat.log 2 q+1) q (EdgeTape.TagClock.count q)

theorem loaded_word (t q : ℕ) (xs f h u : List Bool) :
    EdgeTape.TagClock.Loaded (Nat.log 2 q+1) q (start (pack t q xs f) h u).2.1 := by
  rw [start_eq]
  exact EdgeTape.TagClock.loaded q (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q) _
    (convert_eq q (tag t xs) f h u).2.2.1

/-- The equivalence does not require the suffix to be a graph.
Failure propagates without entering the new generator. -/
theorem tagLink_eq (t B q m : ℕ) (xs f h u g : List Bool) :
    let x := pack t q xs f
    tagLink t B q m x h u g =
      (bankLink t B q m x h u g).map (fun z => (z.1,z.2.1,z.2.2+tagFee q)) := by
  let w := (start (pack t q xs f) h u).2.1
  have eq : w.live = List.ofFn (digits (Nat.log 2 q+1) q) :=
    (convert_eq q (tag t xs) f h u).2.2.1
  have fit := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have link := fun N x a data s => EdgeTape.TagClock.link_eq (Nat.log 2 q) q t N
    (Nat.log 2 m+1+B) m w x a data s fit eq
  dsimp only [w] at link
  dsimp only [tagLink,bankLink]
  generalize edgeScan t B q m (start (pack t q xs f) h u).1 (start (pack t q xs f) h u).2.1 g = v
  cases v.1.1.pc <;> cases v.1.1.user.current <;>
    simp only [link,Option.map,tagFee,add_assoc]

theorem tagLink_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let m := td.introEdges.card
    let x := prefixed t xs (spent t q xs f h u)
    let y := production t B td.nodeCount q m x
    tagLink t B q m (pack t q xs f) h u g =
      some (y.1,td.nodeCount,y.2+Control.overhead t td+increase t td+bankCharge t B td+tagFee q) := by
  simp only [tagLink_eq,bankLink_named valid B a Q D,Option.map]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.loaded_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.tagLink_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.tagLink_named
