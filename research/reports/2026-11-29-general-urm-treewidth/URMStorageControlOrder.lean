import URMStorageControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Three levels per unconsumed selector leave room for both
phases of its predecessor and a return to the selector test. -/
def phaseRank : Node → ℕ
  | .next r _ _ _ => 3*r.live.length+3
  | .reading r _ _ s _ => 3*r.live.length+(if s.phase = .done then 4 else 5)
  | .rewind .. => 2
  | .output .. => 1
  | .halt .. => 0

def localRank : Node → ℕ
  | .next .. => 0
  | .reading _ _ _ s _ =>
    if s.phase = .done then s.ordered.live.length else Spindle.remaining s
  | .rewind _ _ s _ => s.saved.live.length
  | .output _ _ _ w _ => w.live.length
  | .halt .. => 0

def earlier (y x : Node) : Prop :=
  phaseRank y < phaseRank x ∨ (phaseRank y = phaseRank x ∧ localRank y < localRank x)

theorem field_earlier (r : Head) (l a : Bool) (s : Spindle.State) (w : Head)
    (h : s.phase ≠ .done) :
    earlier (.reading r l a (Spindle.step s) w) (.reading r l a s w) := by
  have less := Spindle.remaining_step s h
  by_cases t : (Spindle.step s).phase = .done
  · left
    simp only [phaseRank,t,h,if_true,if_false]
    omega
  · right
    simp only [phaseRank,localRank,h,t,if_false]
    omega

theorem pop_short {r q : Head} {b : Bool} (h : getBit r = some (b,q)) :
    q.live.length+1 = r.live.length := by
  obtain ⟨xs,f⟩ := r
  cases xs with
  | nil => cases h
  | cons x xs =>
    simp only [getBit,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.2] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.field_earlier
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.pop_short
