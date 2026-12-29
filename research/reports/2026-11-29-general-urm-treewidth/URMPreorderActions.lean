import URMPreorderMotion

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

def node (x y : Cursor b d) : Prop :=
  ∃ i j k, Path x.input i y.input ∧ Path (fresh x.out) j (fresh y.out) ∧
    Path x.saved k y.saved ∧ x.cost+i+j+k ≤ y.cost

theorem still (x : Cursor b d) : node x x :=
  ⟨0,0,0,.idle _,.idle _,.idle _,le_rfl⟩

theorem pairIn (x y : Bool) (xs f : List Bool) :
    Path ⟨x::y::xs,f⟩ 4 ⟨xs,y::x::f⟩ :=
  .chain (.read x _ _) (.read y _ _)

theorem pairOut (x y : Bool) (dst : List Bool) :
    Path (fresh dst) 4 (fresh (y::x::dst)) :=
  .chain (.write x _) (.write y _)

theorem leaf (r : Bank b d) (xs f dst : List Bool) (s : Head) (p : ℕ) :
    let x : Cursor b d := ⟨some r,⟨false::false::xs,f⟩,dst,s,p⟩
    node x (step x) := by
  intro x
  unfold x
  rw [step,resume]
  split
  · exact ⟨4,4,0,pairIn false false xs f,pairOut false false dst,.idle _,
      by change p+4+4+0 ≤ p+9; omega⟩
  · obtain ⟨k,z,le⟩ := restoring b d s
    exact ⟨4,4,k,pairIn false false xs f,pairOut false false dst,z,
      by change p+4+4+k ≤ p+9+(restore b d s).2.2; omega⟩

theorem unary (r : Bank b d) (drop : Bool) (xs f dst : List Bool) (s : Head) (p : ℕ) :
    let x : Cursor b d := ⟨some r,⟨true::false::drop::xs,f⟩,dst,s,p⟩
    node x (step x) := by
  let h : Head := ⟨xs,drop::false::true::f⟩
  let v := Preorder.name d h
  let a := if drop then seek (unused r) else seek (matchesWord r v.1)
  obtain ⟨i,u,ui⟩ := reading d h
  obtain ⟨j,w,wj⟩ := marking a.value (drop::false::true::dst)
  have left := ((pairIn true false (drop::xs) f).chain (.read drop xs (false::true::f))).chain u
  have right := ((pairOut true false dst).chain (.write drop _)).chain w
  refine ⟨4+2+i,4+2+j,0,left,right,.idle _,?_⟩
  simp only [step]
  dsimp only [a,v,h] at wj
  omega

theorem edge (r : Bank b d) (xs f dst : List Bool) (s : Head) (p : ℕ) :
    let x : Cursor b d := ⟨some r,⟨true::true::xs,f⟩,dst,s,p⟩
    node x (step x) := by
  let h : Head := ⟨xs,true::true::f⟩
  let x := Preorder.name d h
  let y := Preorder.name d x.2
  let a := (seek (matchesWord r x.1)).value
  let z := (seek (matchesWord r y.1)).value
  let l := address b a (true::true::dst)
  let t := address b z l.1
  let m := send (List.ofFn x.1) t.1
  let n := send (List.ofFn y.1) m.1
  obtain ⟨i,u,ui⟩ := reading d h
  obtain ⟨j,w,wj⟩ := reading d x.2
  obtain ⟨k,e,ek⟩ := marking a (true::true::dst)
  obtain ⟨q,g,gq⟩ := marking z l.1
  have left := ((pairIn true true xs f).chain u).chain w
  have right := (((pairOut true true dst).chain e).chain g).chain (sending (List.ofFn x.1) t.1)
  refine ⟨4+i+j,4+k+q+m.2+n.2,0,left,right.chain (sending (List.ofFn y.1) m.1),.idle _,?_⟩
  simp only [step]
  dsimp only [n,m,t,l,z,a,y,x,h] at ek gq ⊢
  omega

theorem node_step (v : Cursor b d) : node v (step v) := by
  obtain ⟨o,⟨xs,f⟩,dst,s,p⟩ := v
  cases o with
  | none => exact still _
  | some r =>
    cases xs with
    | nil => exact still _
    | cons a xs =>
      cases xs with
      | nil => cases a <;> exact still _
      | cons x xs =>
        cases a <;> cases x
        · exact leaf _ _ _ _ _ _
        · refine ⟨4,4,_,pairIn false true xs f,pairOut false true dst,saving r s,?_⟩
          simp only [step]
          omega
        · cases xs with
          | nil => exact still _
          | cons drop xs => exact unary _ _ _ _ _ _ _
        · exact edge _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.still
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.pairIn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.pairOut
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.leaf
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.unary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Motion.node_step
