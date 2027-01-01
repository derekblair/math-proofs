import URMDirectSingle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open CodeGen.Roster
open Sequential.Serial (forkFee)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy_eq)

variable {b : ℕ} {us : List (State b)}

abbrev TagLoop (xs : List Bool) := Meter × Reload.Source ⟨xs,[]⟩

section
open Sequential.Serial.Ribbon

/-- All four fork heads at a pause, with the actual free cells
carried in the loop. This concerns only the tag refresh. -/
def tagPause {xs : List Bool} (v : TagLoop xs) (i : ℕ) :=
  let s := Spindle.ForkStep.start v.2.word [] v.2.left v.2.right
  Spindle.ForkStep.size (Spindle.ForkStep.after .copy i s)

theorem tagPause_le {xs : List Bool} (v : TagLoop xs) (i : ℕ) :
    tagPause v i ≤ 4*xs.length := by
  refine (Reload.refresh_space v.2 i).trans ?_
  simp only [Spindle.cells,List.length_nil]
  omega

end

/-- Refresh the same saved field on every return from the child
reader. The guard consumes the new copy. Both reversal heads and
the restored source pass to the next row, including stale cells. -/
def tagStep (xs : List Bool) (f : Key b → List Bool → Bank → Meter)
    (k : Key b) (v : TagLoop xs) : TagLoop xs :=
  let r := Reload.refresh v.2
  let y := f k r.2.made (enter v.1.1)
  ((leave y.1,v.1.2+(r.2.extra+y.2)),r.1)

def tagModel (xs : List Bool) (step : State b → Bank → Bank) (fee : State b → ℕ)
    (u : State b) (v : TagLoop xs) : TagLoop xs :=
  (billed (step u) (forkFee xs.length+fee u) v.1,(Reload.refresh v.2).1)

theorem tagStep_eq (xs : List Bool) (f : Key b → List Bool → Bank → Meter)
    (step : State b → Bank → Bank) (fee : State b → ℕ)
    (ok : ∀ k z, f k xs z = (step (row k) z,fee (row k))) (k : Key b) :
    tagStep xs f k = tagModel xs step fee (row k) := by
  funext v
  simp only [tagStep,Reload.refresh_eq,portCopy_eq,Sequential.Serial.duplicate_eq,ok,tagModel,billed]

/-- Project only the bill and bank. The free cells need not
match their contents at the start of the scan. -/
theorem tagFold (xs : List Bool) (step : State b → Bank → Bank) (fee : State b → ℕ)
    (us : List (State b)) (v : TagLoop xs) :
    (us.foldr (tagModel xs step fee) v).1 =
      us.foldr (fun u => billed (step u) (forkFee xs.length+fee u)) v.1 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldr_cons,List.foldr_cons]
    change billed (step u) (forkFee xs.length+fee u) (us.foldr (tagModel xs step fee) v).1 = _
    rw [ih]

def tagPass (c d : Clock b) (s : Source us) (g : ∀ u ∈ us, Good u)
    (xs : List Bool) (f : Key b → List Bool → Bank → Meter)
    (step : State b → Bank → Bank) (fee : State b → ℕ)
    (ok : ∀ k z, f k xs z = (step (row k) z,fee (row k))) (z : Bank) : Layer b :=
  let y := repeatable c s g (tagStep xs f) (tagModel xs step fee)
    (tagStep_eq xs f step fee ok) ((z,0),Reload.seed ⟨xs,[]⟩)
  ((y.1.1.1.1,y.1.2+y.1.1.1.2),y.2.1,d)

theorem tagPass_eq (c d : Clock b) (s : Source us) (g : ∀ u ∈ us, Good u)
    (xs : List Bool) (f : Key b → List Bool → Bank → Meter)
    (step : State b → Bank → Bank) (fee : State b → ℕ)
    (ok : ∀ k z, f k xs z = (step (row k) z,fee (row k))) (z : Bank) :
    tagPass c d s g xs f step fee ok z =
      ((single s g step z,frames us + (us.map (fun u => forkFee xs.length+fee u)).sum),c,d) := by
  simp only [tagPass,repeatable_eq,tagFold,bill_eq us step (fun u => forkFee xs.length+fee u),
    zero_add,frames,single,sweep_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.tagPause_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.tagStep_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.tagFold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.tagPass_eq
