import URMTagClockInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape Routing
variable {d : ℕ}

/-- A row saves the decremented outer counter and the left
endpoint. No growing stack of pending rows is required. -/
inductive Phase (d : ℕ) where
  | outer (r x : Bus d)
  | inner (saved x r y : Bus d)
  | stopped

structure Cursor (d : ℕ) where
  phase : Phase d
  bits : List Bool
  paid : ℕ

/-- One carry test per active transition. A successful inner
transition also pushes one pair. The meter never controls a branch. -/
def step (z : Cursor d) : Cursor d :=
  match z.phase with
  | .outer r x =>
    let a := down r
    let p := z.paid+price d+1
    if a.value.2 then ⟨.inner a.value.1 x r x,z.bits,p⟩
    else ⟨.stopped,z.bits,p⟩
  | .inner k x r y =>
    let a := down r
    let p := z.paid+price d+1
    if a.value.2 then
      let t := send (List.ofFn (concatenate x y)) z.bits
      ⟨.inner k x a.value.1 (up y),t.1,p+t.2+price d⟩
    else ⟨.outer k (up x),z.bits,p+price d⟩
  | .stopped => z

inductive Walk : Cursor d → ℕ → Cursor d → Prop where
  | idle (z : Cursor d) : Walk z 0 z
  | next {x z : Cursor d} {n : ℕ} :
      x.phase ≠ .stopped → Walk (step x) n z → Walk x (n+1) z

theorem Walk.join {x y z : Cursor d} {i j : ℕ}
    (a : Walk x i y) (b : Walk y j z) : Walk x (i+j) z := by
  induction a with
  | idle => rw [zero_add]; exact b
  | next active _ ih =>
    rw [Nat.succ_add]
    exact .next active (ih b)

/-- Any other walk from the same entry is a prefix up to the
terminal state. There is no transition out of a stopped cursor. -/
theorem Walk.suffix {x z : Cursor d} {n : ℕ} (run : Walk x n z)
    (done : z.phase = .stopped) {u : Cursor d} {i : ℕ} (part : Walk x i u) :
    ∃ j, Walk u j z ∧ i+j = n := by
  induction part generalizing n z with
  | idle => exact ⟨_,run,zero_add _⟩
  | next active _ ih =>
    cases run with
    | idle => exact (active done).elim
    | next _ rest =>
      obtain ⟨j,h,e⟩ := ih rest done
      exact ⟨j,h,by omega⟩

theorem step_moves (z : Cursor d) :
    ∃ i, Motion.Path (Motion.fresh z.bits) i (Motion.fresh (step z).bits) ∧
      z.paid+i ≤ (step z).paid := by
  obtain ⟨phase,s,p⟩ := z
  cases phase with
  | stopped => exact ⟨0,.idle _,le_rfl⟩
  | outer r x =>
    cases h : (down r).value.2 <;> simp only [step,h,if_pos (rfl : true = true),if_true,Bool.false_eq_true,if_false]
      <;> exact ⟨0,.idle _,by omega⟩
  | inner k x r y =>
    cases h : (down r).value.2 with
    | false =>
      simp only [step,h,Bool.false_eq_true,if_false]
      exact ⟨0,.idle _,by omega⟩
    | true =>
      simp only [step,h,if_pos (rfl : true = true),if_true]
      exact ⟨_,Motion.sending (List.ofFn (concatenate x y)) s,by omega⟩

theorem Walk.moves {x z : Cursor d} {n : ℕ} (path : Walk x n z) :
    ∃ i, Motion.Path (Motion.fresh x.bits) i (Motion.fresh z.bits) ∧ x.paid+i ≤ z.paid := by
  induction path with
  | idle => exact ⟨0,.idle _,le_rfl⟩
  | @next x z n _ _ ih =>
    obtain ⟨i,a,c⟩ := step_moves x
    obtain ⟨j,b,e⟩ := ih
    exact ⟨i+j,.chain a b,by omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Walk.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Walk.suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.step_moves
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Walk.moves
