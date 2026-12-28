import URMForkStepTurnPair
import URMStoragePush

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
open Forest.Stream.Returns (Head putBit getBit)

def level (s : Stage) : ℕ := if s.first then 1 else 0

theorem tick_lt {s v : Stage} {p : ℕ} (go : tick s = some (p,v)) :
    level v < level s ∨ (level v = level s ∧ rank v.data < rank s.data) := by
  cases e : step .copy s.data with
  | none => simp only [tick,e] at go <;> cases go
  | some pair =>
    obtain ⟨q,u⟩ := pair
    simp only [tick,e] at go
    cases go
    have h := step_lt e
    cases c : u.pc with
    | done =>
      cases a : s.first
      · exact Or.inr ⟨by simp [level,attach,a,c],by simpa [attach,a,c] using h⟩
      · exact Or.inl (by simp [level,attach,a,c])
    | read | mirror | inspect | gate | record | restore | returnBit | collect | give =>
      simp only [attach,c]
      exact Or.inr ⟨rfl,h⟩

def runPair (s : Stage) (j p : ℕ) : Stage × ℕ × ℕ :=
  match go : tick s with
  | none => (s,j,p)
  | some (q,v) => runPair v (j+1) (p+q)
termination_by (level s,rank s.data)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level v,rank v.data) (level s,rank s.data)
  rcases tick_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem Route.run_eq {x y : Stage} {j p : ℕ} (tr : Route x j p y)
    (stop : tick y = none) (i q : ℕ) :
    runPair x i q = (y,i+j,q+p) := by
  revert i q
  revert stop
  induction tr with
  | nil =>
    intro stop i q
    rw [runPair]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop i q
    rw [runPair]
    simp only [go]
    rw [ih stop,add_assoc,add_assoc]

theorem run_pair (x t d : Head) :
    let a := turn x t
    let b := turn a.dst d
    runPair (beginPair x t d) 0 0 =
      (endPair a b,2*x.live.length+1+(2*a.dst.live.length+1),a.work+b.work) := by
  simpa only [zero_add] using (pair_path x t d).run_eq rfl 0 0

def prepend (x t d : Head) : Head × Head × ℕ :=
  let v := runPair (beginPair x t d) 0 0
  (v.1.data.right,v.1.data.made,v.2.2)

theorem prepend_eq (x t d : Head) : prepend x t d = Raw.Storage.prepend x t d := by
  rw [prepend,run_pair] <;> rfl

theorem run_prepend (x t d : Head) (empty : t.live = []) :
    let a := turn x t
    let b := turn a.dst d
    runPair (beginPair x t d) 0 0 = (endPair a b,4*x.live.length+2,10*x.live.length+2) := by
  have len := (turn_eq x t).2.1
  rw [empty,List.append_nil] at len
  have fee := (turn_eq (turn x t).dst d).2.2.1
  rw [len,List.length_reverse] at fee
  simp only [run_pair,fee,(turn_eq x t).2.2.1,len,List.length_reverse,
    show 2*x.live.length+1+(2*x.live.length+1) = 4*x.live.length+2 by omega,
    show 5*x.live.length+1+(5*x.live.length+1) = 10*x.live.length+2 by omega]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.tick_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.Route.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.run_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.prepend_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.run_prepend
