import URMStreamMarkCost
import URMStreamMarkDevice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Template Sequential
open TableTape.Tags (scriptCharge linkRows linkRows_eq)
variable {b w h n m : ℕ}

/-- Read the child descriptions before this node's payloads. The
extra gate counter is just the arithmetic of the payload readers.
Traffic includes header transfers and head movements. Each top-level
field can start on any scratch contents by drive_eq. The description
itself is charged by the enclosing linker. The inner gates count assembly. -/
def readNode (b : ℕ) : ℕ → List Bool → Buffer w h n m →
    Tally (Readout (Output (Pool w h n m)))
  | _k+1, false::_::s, buf =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.actions w n m) [] [] u.value.rest
    let z := linkRows buf u.value.value (x.value.value.map (startTask h))
    ⟨⟨z,x.value.rest,u.value.reads+x.value.reads+2⟩,
      u.gates+x.gates,u.traffic+x.traffic,u.control+x.control+2⟩
  | k+1, true::false::s, buf =>
    let a := readNode b k s buf
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] a.value.rest
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.actions w n m)) [] [] u.value.rest
    let child := a.value.value
    let z := linkRows child.value.buf u.value.value (unary child.value.rows x.value.value)
    ⟨⟨chargeEarlier child.gates z,x.value.rest,a.value.reads+u.value.reads+x.value.reads+2⟩,
      a.gates+u.gates+x.gates,a.traffic+u.traffic+x.traffic,a.control+u.control+x.control+2⟩
  | k+1, true::true::s, buf =>
    let a := readNode b k s buf
    let d := readNode b k a.value.rest a.value.value.value.buf
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] d.value.rest
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    let l := a.value.value
    let r := d.value.value
    let z := linkRows r.value.buf u.value.value (binary l.value.rows r.value.rows x.value.value)
    ⟨⟨chargeEarlier (l.gates+r.gates) z,x.value.rest,
        a.value.reads+d.value.reads+u.value.reads+x.value.reads+2⟩,
      a.gates+d.gates+u.gates+x.gates,a.traffic+d.traffic+u.traffic+x.traffic,
      a.control+d.control+u.control+x.control+2⟩
  | _, s, buf => ⟨⟨linkRows (b := b) buf [] [],s,0⟩,0,0,0⟩

theorem readNode_eq (data : Script b w n m) (ok : Fits data) (fuel : ℕ)
    (le : Template.depth data ≤ fuel) (tail : List Bool) (buf : Buffer w h n m) :
    readNode b fuel (tape data ++ tail) buf =
      ⟨⟨assemble data buf,tail,(tape data).length⟩,
        scriptCharge gates data,4*headers data,
        scriptPrice data+scriptCharge carries data+headers data⟩ := by
  have seed := Marks.nest (seedField w n m) (Marks.action w n m) (fun _ => 2)
    (fun _ => 0) (Marks.action_eq (w := w) (n := n) (m := m))
  have one := Marks.nest (series (seedField w n m)) (Marks.batch (Marks.action w n m))
    actionPrice seedHeaders seed
  have two := Marks.nest (series (series (seedField w n m)))
    (Marks.batch (Marks.batch (Marks.action w n m))) (listPrice actionPrice)
    (listPrice seedHeaders) one
  unfold Marks.Exact at seed one two
  revert ok fuel le tail buf
  induction data with
  | leaf us xs =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      simp only [tape,List.cons_append,List.append_assoc,readNode,Marks.Head.drive_eq,
        Marks.payloads_eq us ok,
        seed,linkRows_eq,assemble,scriptPrice,scriptCharge,headers,
        List.length_cons,List.length_append,actionPrice,seedHeaders,add_assoc]
        <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)
  | one c us xs ih =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      have sub : Template.depth c ≤ j := Nat.le_of_succ_le_succ le
      simp only [tape,List.cons_append,List.append_assoc,readNode,Marks.Head.drive_eq,
        ih ok.1 j sub,
        Marks.payloads_eq us ok.2,one,linkRows_eq,assemble,
        scriptPrice,scriptCharge,headers,List.length_cons,List.length_append,
        add_assoc] <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)
  | two l r us xs il ir =>
    intro ok fuel le tail buf
    cases fuel with
    | zero => simp [Template.depth] at le
    | succ j =>
      have sub : max (Template.depth l) (Template.depth r) ≤ j := Nat.le_of_succ_le_succ le
      have hl := (le_max_left _ _).trans sub
      have hr := (le_max_right _ _).trans sub
      simp only [tape,List.cons_append,List.append_assoc,readNode,Marks.Head.drive_eq,
        il ok.1 j hl,ir ok.2.1 j hr,
        Marks.payloads_eq us ok.2.2,two,linkRows_eq,assemble,
        scriptPrice,scriptCharge,headers,List.length_cons,List.length_append,
        add_assoc] <;> congr 1 <;> first | rfl | omega | (congr 1 <;> omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.readNode_eq
