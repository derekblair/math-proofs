import URMFeedPair

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon hiding inspect
open Sequential.Serial.Memory.Frame (marks)

/-- A successful sample vacates precisely the bit it saves. A padded
sample changes neither list. This invariant spans both field reads. -/
def aligned (f : List Bool) (s : Spindle.State) :=
  s.source.free = s.saved.live ++ f

theorem aligned_step (f : List Bool) (s : Spindle.State) (h : aligned f s) :
    aligned f (Spindle.step s) := by
  obtain ⟨pc,⟨xs,g⟩,⟨ys,k⟩,d,u,⟨zs,l⟩,v⟩ := s
  change k = d.live ++ f at h
  subst k
  cases pc with
  | done => rfl
  | gather => cases xs <;> cases ys <;> rfl
  | deliver => cases zs <;> rfl

theorem aligned_end {s z : Spindle.State} {j p : ℕ} (f : List Bool)
    (tr : Spindle.Trace s j p z) (h : aligned f s) : aligned f z := by
  induction tr with
  | stop => exact h
  | tick s _ _ ih => exact ih (aligned_step f s h)

theorem aligned_field (t x y : Head) (f : List Bool) (h : x.free = y.live ++ f) :
    aligned f (getField t x y).1 := by
  rw [getField_eq]
  exact aligned_end f (Spindle.run_trace (startField t x y)) h

theorem stage_exact {b : ℕ} (t x : Head) (ht : t.live = marks b) :
    (stage t x).source = x := by
  let a := (getField t x blank).1
  let c := (nextField a).1
  have one : aligned x.free a := aligned_field t x blank x.free rfl
  have two : c.source.free = c.saved.live ++ x.free :=
    aligned_field a.renewed a.source a.saved x.free one
  have free : (stage t x).source.free = x.free := by
    simp only [stage,Spindle.ForkStep.Turn.transfer_eq]
    change (Spindle.turn c.saved c.source).dst.free = x.free
    have src : c.source = ⟨c.source.live,c.saved.live ++ x.free⟩ := by rw [← two]
    rw [src]
    exact congrArg Head.free (Spindle.turn_back c.saved.live c.saved.free c.source.live x.free)
  have live := (stage_spec t x ht).2.2.2.1
  exact congrArg₂ Head.mk live free

variable {b : ℕ}

/-- Every marked row can be read again with all stale cells
unchanged, including after the last row of the inner scan. -/
theorem route_exact (u : State b) (xs f : List Bool) (t : Head) (ht : t.live = marks b) :
    (route t (marked u xs f)).source = marked u xs f := by
  rw [marked_eq]
  have restore (x : Head) := stage_exact t x ht
  simp only [route,header_eq,restore,Spindle.ForkStep.Turn.transfer_eq,
    Spindle.turn_back,List.reverse_reverse]

theorem inspect_exact (u v : State b) (w : Head) (hw : w.live.length = b)
    (xs ys f g : List Bool) :
    let x := marked u xs f
    let y := marked v ys g
    let z := inspect w x y
    z.width = w ∧ z.left = x ∧ z.right = y := by
  have k := (clock_eq w).2.1
  rw [hw] at k
  have t := (route_spec u xs f _ k).1
  refine ⟨(clock_eq w).1,route_exact u xs f _ k,?_⟩
  simp only [inspect,t]
  exact route_exact v ys g (timer b) rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.aligned_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.aligned_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.aligned_field
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.stage_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.route_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.inspect_exact
