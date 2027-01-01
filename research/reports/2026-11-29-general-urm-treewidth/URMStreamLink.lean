import URMStreamFields
import URMStreamTagLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
open Linker Linker.Template Dense Sequential
variable {w h n m : ℕ}

/-- Parse and assemble in one traversal. The right child receives
the buffer left by the left child, and each node consumes its own
raw and action fields only after all its children. -/
def linkNode (b : ℕ) : ℕ → List Bool → Buffer w h n m → Checked (Output (Pool w h n m))
  | _k+1, false::_::s, buf =>
    let u := (repeated (rawReader b)).get s
    let x := (repeated (seedReader w n m)).get u.out.rest
    let z := TableTape.Tags.linkRows buf u.out.value (x.out.value.map (startTask h))
    ⟨⟨z,x.out.rest,u.out.reads+x.out.reads+2⟩,u.tests+x.tests+2,
      Nat.add_le_add_right (Nat.add_le_add u.small x.small) 2⟩
  | k+1, true::false::s, buf =>
    let a := linkNode b k s buf
    let u := (repeated (rawReader b)).get a.out.rest
    let x := (repeated (repeated (seedReader w n m))).get u.out.rest
    let child := a.out.value
    let z := TableTape.Tags.linkRows child.value.buf u.out.value (unary child.value.rows x.out.value)
    ⟨⟨chargeEarlier child.gates z,x.out.rest,a.out.reads+u.out.reads+x.out.reads+2⟩,
      a.tests+u.tests+x.tests+2,
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a.small u.small) x.small) 2⟩
  | k+1, true::true::s, buf =>
    let a := linkNode b k s buf
    let d := linkNode b k a.out.rest a.out.value.value.buf
    let u := (repeated (rawReader b)).get d.out.rest
    let x := (repeated (repeated (repeated (seedReader w n m)))).get u.out.rest
    let l := a.out.value
    let r := d.out.value
    let z := TableTape.Tags.linkRows r.value.buf u.out.value (binary l.value.rows r.value.rows x.out.value)
    ⟨⟨chargeEarlier (l.gates+r.gates) z,x.out.rest,
        a.out.reads+d.out.reads+u.out.reads+x.out.reads+2⟩,
      a.tests+d.tests+u.tests+x.tests+2,
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add a.small d.small) u.small) x.small) 2⟩
  | _, s, buf => ⟨⟨TableTape.Tags.linkRows (b := b) buf [] [],s,0⟩,0,le_rfl⟩

theorem linkNode_eq (b k : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    (linkNode b k s buf).out =
      let p := parse b w n m k s
      ⟨assemble p.value buf,p.rest,p.reads⟩ := by
  induction k generalizing s buf with
  | zero => rfl
  | succ k ih =>
    cases s with
    | nil => rfl
    | cons a s =>
      cases s with
      | nil => cases a <;> rfl
      | cons d s =>
        cases a <;> cases d <;>
          simp only [linkNode,TableTape.Tags.linkRows_eq,ih,Reader.agrees,parse,assemble]

theorem linkNode_prefix {b : ℕ} (data : Script b w n m) (k : ℕ) (le : Template.depth data ≤ k)
    (tail : List Bool) (buf : Buffer w h n m) :
    (linkNode b k (tape data ++ tail) buf).out =
      ⟨assemble data buf,tail,(tape data).length⟩ := by
  simp only [linkNode_eq,parse_spec data k le tail]

variable {k : ℕ}

def link (t D g m : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) : Checked (Output (Streams m)) :=
  let h := Selector.addrWidth D (t+1)
  let a := linkNode (t+1) D s (emptyBuffer ((k+1)+(k+1)) h n m)
  let p := sealCatalog t a.out.value.value
  let z := layoutWith g pairs rows p.value
  ⟨⟨⟨z.value,(p.gates+a.out.value.gates)+z.gates⟩,a.out.rest,a.out.reads⟩,a.tests,a.small⟩

theorem link_eq (t D g m : ℕ) (pairs : List (Bus (k+1) × Bus (k+1)))
    (rows : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    (link t D g m pairs rows s).out = Template.consume t D g m pairs rows s := by
  simp only [link,linkNode_eq,Template.consume,linkBits,Linker.produce]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.linkNode_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.linkNode_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.link_eq
