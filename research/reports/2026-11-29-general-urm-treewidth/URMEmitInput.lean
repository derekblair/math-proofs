import URMEmitStage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open KeyBits Routing

def timer (b : ℕ) : Head := ⟨marks b,[]⟩
def payload {d : ℕ} (x : Bus d) : Head := ⟨List.ofFn x,[]⟩

theorem row_spec (b n m : ℕ) (x : Bus (rowWidth b n m)) :
    let p := (Canon.layout b n m).parse x
    let z := stage (timer b) (payload x)
    z.timer = timer b ∧ z.active = ⟨maskBits p.1,[]⟩ ∧ z.used = ⟨maskBits p.2.1,[]⟩ ∧
      z.source.live = List.ofFn x ∧ z.work ≤ 44*b+5 := by
  obtain ⟨clock,first,second,back,cost⟩ := stage_spec (b := b) (timer b) (payload x) rfl
  obtain ⟨a,c⟩ := ports b n m x
  exact ⟨clock,first.trans (congrArg (fun xs => Head.mk xs []) a),
    second.trans (congrArg (fun xs => Head.mk xs []) c),back,cost⟩

structure Prepared where
  left : Head
  right : Head
  machine : Frame
  work : ℕ

/-- One unary clock runs through all four fields and into the
writer. Both source heads are back at their starting positions. -/
def prepare (t x y : Head) : Prepared :=
  let a := stage t x
  let c := stage a.timer y
  ⟨a.source,c.source,⟨.build,c.timer,blank,a.active,c.active,a.used,c.used,
    false,false,true,0,0,0⟩,a.work+c.work⟩

theorem prepare_spec (b n k m j : ℕ) (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j)) :
    let p := (Canon.layout b n m).parse x
    let q := (Canon.layout b k j).parse y
    let u := prepare (timer b) (payload x) (payload y)
    u.machine = entry p q ∧ u.left.live = List.ofFn x ∧ u.right.live = List.ofFn y ∧
      u.work ≤ 88*b+10 := by
  obtain ⟨t,l,u,lx,a⟩ := row_spec b n m x
  obtain ⟨s,r,v,ry,c⟩ := row_spec b k j y
  refine ⟨?_,lx,?_,?_⟩
  · simp only [prepare,t,s,l,r,u,v] <;> rfl
  · simp only [prepare,t,ry]
  · simp only [prepare,t]
    omega

structure Checked where
  left : Head
  right : Head
  reply : Report
  work : ℕ

def checkRows (t x y : Head) : Checked :=
  let u := prepare t x y
  let r := report (run u.machine)
  ⟨u.left,u.right,r,u.work+r.work⟩

theorem checkRows_spec (b n k m j : ℕ) (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j)) :
    let p := (Canon.layout b n m).parse x
    let q := (Canon.layout b k j).parse y
    let z := checkRows (timer b) (payload x) (payload y)
    z.reply = report (run (entry p q)) ∧ z.left.live = List.ofFn x ∧
      z.right.live = List.ofFn y ∧ z.work ≤ 168*b+12 := by
  obtain ⟨state,l,r,fee⟩ := prepare_spec b n k m j x y
  refine ⟨congrArg (fun v => report (run v)) state,l,r,?_⟩
  simp only [checkRows,state,spec]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.row_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.prepare_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.checkRows_spec
