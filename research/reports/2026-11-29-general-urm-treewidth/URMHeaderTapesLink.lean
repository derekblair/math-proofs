import URMHeaderTagLink
import URMTagTapesLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer
open Linker.Allocation.Preorder
open KeyBits (tag)

/-- Keep the original two exits. Only a successful allocator invokes
 the seven-head generator. The old count port is consumed in place. -/
def tapeLink (t B q m : ℕ) (tape : Tape t q) (h u g : List Bool) :
    Option ((IndexTape.Ready m × ℕ) × ℕ × ℕ) :=
  let x := start tape h u
  let v := edgeScan t B q m x.1 x.2.1 g
  let y := v.1
  match y.1.pc,y.1.user.current with
  | .done,some _ =>
    let n := Nat.log 2 m+1+B
    let out := release y.1.user.archive []
    let z := EdgeTape.TagClock.Tapes.link (Nat.log 2 q) t v.2.nodes n m (EdgeTape.TagClock.count q-m)
      x.2.1 v.2.source v.2.gates
      ⟨y.1.input,[]⟩ out.out
    let r := z.1.1
    some ((⟨⟨⟨r.previous.1,z.2.1,[],out.cost⟩,r.previous.2.1,r.previous.2.2⟩,
      r.jobs,r.tables,r.terminal⟩,z.1.2),v.2.nodes,
      y.2+y.1.user.work+y.1.work+x.2.2+(v.2.paid+z.2.2))
  | _,_ => none

def tapeSaving (q : ℕ) := EdgeTape.TagClock.Tapes.savedWork (Nat.log 2 q+1) q

/-- Put the saving back on the new receipt. This form handles failure
and avoids truncated natural subtraction in the successful case. -/
theorem tapeLink_eq (t B q m : ℕ) (xs f h u g : List Bool) :
    let x := pack t q xs f
    tagLink t B q m x h u g =
      (tapeLink t B q m x h u g).map (fun z => (z.1,z.2.1,z.2.2+tapeSaving q)) := by
  let w := (start (pack t q xs f) h u).2.1
  have eq : w.live = List.ofFn (digits (Nat.log 2 q+1) q) :=
    (convert_eq q (tag t xs) f h u).2.2.1
  have fit := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have link := fun N x a data s => EdgeTape.TagClock.Tapes.link_eq (Nat.log 2 q) q t N
    (Nat.log 2 m+1+B) m (EdgeTape.TagClock.count q-m) w x a data s fit eq
  dsimp only [w] at link
  dsimp only [tagLink,tapeLink]
  generalize edgeScan t B q m (start (pack t q xs f) h u).1 (start (pack t q xs f) h u).2.1 g = v
  cases v.1.1.pc <;> cases v.1.1.user.current <;>
    simp only [link,Option.map,tapeSaving,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.tapeLink
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.tapeLink_eq
