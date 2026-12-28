import URMFeedRow
import URMEmitStore

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Memory.Frame (marks)
open KeyBits
open Routing hiding route

/-- Any live word with one cell per slot works. In particular the
unary parameter t together with its stop supplies t+1 slots. -/
def clock (w : Head) := Spindle.ForkStep.execute .one w [] [] []

theorem clock_eq (w : Head) :
    (clock w).kept = w ∧ (clock w).made.live = marks w.live.length ∧
      (clock w).work = 18*w.live.length+3 := by
  have copy := Spindle.fork_measure w [] [] []
  rw [measure_eq] at copy
  refine ⟨?_,?_,Spindle.ForkStep.execute_fee .one w [] [] []⟩
  · simp only [clock,Spindle.ForkStep.execute_eq]
    exact (Spindle.forkHeads_spec (fun _ _ => true) w [] [] []).1
  · simp only [clock,Spindle.ForkStep.execute_eq]
    exact congrArg Sequential.Serial.Copies.made copy

structure Result where
  width : Head
  left : Head
  right : Head
  reply : Report
  work : ℕ

def inspect (w x y : Head) : Result :=
  let k := clock w
  let a := route k.made x
  let c := route a.timer y
  let z := report (run ⟨.build,c.timer,blank,a.active,c.active,a.used,c.used,
    false,false,true,0,0,0⟩)
  ⟨k.kept,a.source,c.source,z,k.work+a.work+c.work+z.work⟩

variable {b : ℕ} (u v : State b)

def budget := 186*b+17+11*(u.1+u.2.1+v.1+v.2.1+6)

theorem budget_le (hu : Good u) (hv : Good v) : budget u v ≤ 318*b+83 := by
  have h := hu.2.1
  have i := hu.2.2.1
  have j := hv.2.1
  have k := hv.2.2.1
  unfold budget
  omega

theorem child_reply :
    (child u.2.2 v.2.2).2.reply = report (run (entry (rowPins u) (rowPins v))) ∧
      80*b+2 ≤ Emit.pairWork u v := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let y := (rowField b v.1 v.2.1).bits v.2.2
  have eq := (prepare_spec b u.1 v.1 u.2.1 v.2.1 x y).1
  unfold x y at eq
  simp only [Emit.pairWork,child,loadChild_eq,stagedRows,front_concat,back_concat,
    checkRows,eq,rowPins,spec]
  exact ⟨rfl,Nat.le_add_left _ _⟩

theorem inspect_spec (w : Head) (hw : w.live.length = b) (xs ys f g : List Bool) :
    let x := marked u xs f
    let y := marked v ys g
    let z := inspect w x y
    z.width = w ∧ z.left.live = x.live ∧ z.right.live = y.live ∧
      z.reply = (child u.2.2 v.2.2).2.reply ∧ z.work ≤ budget u v := by
  obtain ⟨kept,timerBits,fee⟩ := clock_eq w
  rw [hw] at timerBits fee
  obtain ⟨t,l,a,lx,p⟩ := route_spec u xs f _ timerBits
  obtain ⟨s,r,c,ry,q⟩ := route_spec v ys g (timer b) rfl
  have same : (inspect w (marked u xs f) (marked v ys g)).reply =
      report (run (entry (rowPins u) (rowPins v))) := by
    simp only [inspect,t,s,l,r,a,c] <;> rfl
  refine ⟨kept,lx,?_,same.trans (child_reply u v).1.symm,?_⟩
  · simp only [inspect,t,ry]
  · change (clock w).work + (route (clock w).made (marked u xs f)).work +
      (route (route (clock w).made (marked u xs f)).timer (marked v ys g)).work +
      (inspect w (marked u xs f) (marked v ys g)).reply.work ≤ budget u v
    rw [same,spec,t,fee]
    unfold budget
    omega

theorem packed_pair (t : ℕ) (hb : t+1 = b) (us vs : List (State b)) (xs ys f g h : List Bool) :
    let w : Head := ⟨tag t [],h⟩
    let x : Head := ⟨TableTape.pack (u::us) ++ xs,f⟩
    let y : Head := ⟨TableTape.pack (v::vs) ++ ys,g⟩
    let z := inspect w x y
    z.width = w ∧ z.left.live = x.live ∧ z.right.live = y.live ∧
      z.reply = (child u.2.2 v.2.2).2.reply ∧ z.work ≤ budget u v := by
  have len : (tag t []).length = b := by simp only [tag_length,List.length_nil,add_zero,hb]
  simp only [TableTape.pack,List.cons_append,List.append_assoc]
  exact inspect_spec u v ⟨tag t [],h⟩ len (TableTape.pack us ++ xs) (TableTape.pack vs ++ ys) f g

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.clock_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.budget_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.child_reply
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.inspect_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.packed_pair
