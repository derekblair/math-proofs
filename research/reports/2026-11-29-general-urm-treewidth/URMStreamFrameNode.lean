import URMStreamFrameCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Template Sequential
open TableTape.Tags (scriptCharge linkRows linkRows_eq)
variable {b w h n m : ℕ}

/-- Read the child descriptions before this node's payloads. The
extra gate counter is just the arithmetic of the payload readers.
The inner output retains the original gate count for the linker. -/
def readNode (b : ℕ) : ℕ → List Bool → Buffer w h n m →
    TableTape.Raw.Meter (Readout (Output (Pool w h n m)))
  | _k+1, false::_::s, buf =>
    let u := group b s
    let x := (repeated (seedReader w n m)).get u.value.rest
    let z := linkRows buf u.value.value (x.out.value.map (startTask h))
    ⟨⟨z,x.out.rest,u.value.reads+x.out.reads+2⟩,u.gates,u.tests+x.tests+2⟩
  | k+1, true::false::s, buf =>
    let a := readNode b k s buf
    let u := group b a.value.rest
    let x := (repeated (repeated (seedReader w n m))).get u.value.rest
    let child := a.value.value
    let z := linkRows child.value.buf u.value.value (unary child.value.rows x.out.value)
    ⟨⟨chargeEarlier child.gates z,x.out.rest,a.value.reads+u.value.reads+x.out.reads+2⟩,
      a.gates+u.gates,a.tests+u.tests+x.tests+2⟩
  | k+1, true::true::s, buf =>
    let a := readNode b k s buf
    let d := readNode b k a.value.rest a.value.value.value.buf
    let u := group b d.value.rest
    let x := (repeated (repeated (repeated (seedReader w n m)))).get u.value.rest
    let l := a.value.value
    let r := d.value.value
    let z := linkRows r.value.buf u.value.value (binary l.value.rows r.value.rows x.out.value)
    ⟨⟨chargeEarlier (l.gates+r.gates) z,x.out.rest,
        a.value.reads+d.value.reads+u.value.reads+x.out.reads+2⟩,
      a.gates+d.gates+u.gates,a.tests+d.tests+u.tests+x.tests+2⟩
  | _, s, buf => ⟨⟨linkRows (b := b) buf [] [],s,0⟩,0,0⟩

theorem readNode_eq (data : Script b w n m) (ok : Fits data) (fuel : ℕ)
    (le : Template.depth data ≤ fuel) (tail : List Bool) (buf : Buffer w h n m) :
    readNode b fuel (tape data ++ tail) buf =
      ⟨⟨assemble data buf,tail,(tape data).length⟩,
        scriptCharge gates data,scriptPrice data+scriptCharge carries data⟩ := by
  have seed := list_tests (seedReader w n m) (fun _ => 2) (seed_tests w n m)
  have one := list_tests (repeated (seedReader w n m)) actionPrice seed
  have two := list_tests (repeated (repeated (seedReader w n m))) (listPrice actionPrice) one
  revert ok fuel le tail buf
  induction data with
  | leaf us xs =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      simp only [tape,List.cons_append,List.append_assoc,readNode,group_eq us ok,
        Reader.agrees,Codec.correct,seed,linkRows_eq,assemble,scriptPrice,scriptCharge,
        List.length_cons,List.length_append,actionPrice,add_assoc]
        <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)
  | one c us xs ih =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      have sub : Template.depth c ≤ j := Nat.le_of_succ_le_succ le
      simp only [tape,List.cons_append,List.append_assoc,readNode,ih ok.1 j sub,
        group_eq us ok.2,Reader.agrees,Codec.correct,one,linkRows_eq,assemble,
        scriptPrice,scriptCharge,List.length_cons,List.length_append,
        add_assoc] <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)
  | two l r us xs il ir =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      have sub : max (Template.depth l) (Template.depth r) ≤ j := Nat.le_of_succ_le_succ le
      have hl := (le_max_left _ _).trans sub
      have hr := (le_max_right _ _).trans sub
      simp only [tape,List.cons_append,List.append_assoc,readNode,il ok.1 j hl,ir ok.2.1 j hr,
        group_eq us ok.2.2,Reader.agrees,Codec.correct,two,linkRows_eq,assemble,
        scriptPrice,scriptCharge,List.length_cons,List.length_append,
        add_assoc] <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.readNode_eq
