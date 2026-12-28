import URMRelayOrder
import URMRelayExpand

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Only the first argument directs the transitions. The work
meter is inherited. The number of actions is a separate reading. -/
def run (x : Control) (p i : ℕ) : Control × ℕ × ℕ :=
  match go : tick x with
  | none => (x,p,i)
  | some (k,y) => run y (p+k) (i+1)
termination_by (level x,weight x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level y,weight y) (level x,weight x)
  rcases tick_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem reader_positive (v : Spindle.Needle.Frame) (h : v.pc ≠ .stop) :
    0 < (Spindle.Needle.tick v).1 := by
  obtain ⟨pc,s,⟨t,g⟩,⟨r,f⟩,w,k,⟨u,l⟩,y⟩ := v
  change pc ≠ .stop at h
  cases pc with
  | stop => exact False.elim (h rfl)
  | clock => cases t <;> simp only [Spindle.Needle.tick,getBit] <;> decide
  | read => cases r <;> simp only [Spindle.Needle.tick,getBit] <;> decide
  | deliver => cases u <;> simp only [Spindle.Needle.tick,getBit] <;> decide
  | renew | save | hold | send => simp only [Spindle.Needle.tick] <;> decide

theorem positive {x y : Control} {k : ℕ} (go : tick x = some (k,y)) : 0 < k := by
  cases x with
  | halt => cases go
  | next r l s w =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;> decide
  | invert | choose | latch | keep | restore | send =>
    simp only [tick] at go
    cases go
    decide
  | read r l a v w =>
    by_cases h : v.pc = .stop
    · cases e : getBit v.data.ordered with
      | none =>
        simp only [tick,h,if_true,e] at go
        cases go
        decide
      | some pair =>
        obtain ⟨b,q⟩ := pair
        cases a <;> simp only [tick,h,if_true,e,Bool.false_eq_true,if_false] at go <;>
          cases go <;> decide
    · simp only [tick,h,if_false] at go
      cases go
      exact reader_positive v h
  | rewind r l s w =>
    obtain ⟨pc,t,u,⟨xs,f⟩,d,e,z⟩ := s
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;> decide
  | output r l s w t =>
    obtain ⟨xs,f⟩ := w
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;> decide

theorem Trail.run_eq {x y : Control} {p q : ℕ} (tr : Trail x p y q)
    (stop : tick y = none) (i : ℕ) :
    ∃ j, run x p i = (y,q,j) ∧ p+j ≤ q+i := by
  revert stop i
  induction tr with
  | stop x p =>
    intro h i
    refine ⟨i,?_,le_rfl⟩
    rw [run]
    simp only [h]
  | step go _ ih =>
    intro h i
    obtain ⟨j,e,b⟩ := ih h (i+1)
    have a := positive go
    refine ⟨j,?_,by omega⟩
    rw [run]
    simp only [go]
    exact e

theorem run_pick (xs f : List Bool) (v : Pack) :
    ∃ j, run (entry (beginPick xs f v)) v.work 0 =
      (entry (endPick xs f v),(capture xs f v).data.work,j) ∧
      v.work+j ≤ (capture xs f v).data.work :=
  (select_path xs f v).run_eq rfl 0

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.reader_positive
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.positive
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.Trail.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.run_pick
