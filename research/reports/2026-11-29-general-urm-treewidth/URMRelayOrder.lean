import URMRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- A selector mark pays for the latch, reader and keep/discard
phases before the machine returns to the next selector pop. -/
def level : Control → ℕ
  | .next r .. => 5*r.live.length+3
  | .invert r .. | .choose r .. | .latch r .. => 5*r.live.length+7
  | .read r _ _ v _ => 5*r.live.length+(if v.pc = .stop then 5 else 6)
  | .keep r .. => 5*r.live.length+5
  | .rewind .. | .restore .. => 2
  | .output .. | .send .. => 1
  | .halt .. => 0

def weight : Control → ℕ
  | .next .. | .halt .. => 0
  | .invert .. => 3
  | .choose .. => 2
  | .latch .. => 1
  | .read _ _ _ v _ =>
    if v.pc = .stop then 2*v.data.ordered.live.length else Spindle.Needle.rank v
  | .keep _ _ _ s _ => 2*s.ordered.live.length+1
  | .rewind _ _ s _ => 2*s.saved.live.length
  | .restore _ _ _ s _ => 2*s.saved.live.length+1
  | .output _ _ _ w _ => 2*w.live.length
  | .send _ _ _ _ w _ => 2*w.live.length+1

def before (y x : Control) :=
  level y < level x ∨ (level y = level x ∧ weight y < weight x)

theorem read_lt (r : Head) (l a : Bool) (v : Spindle.Needle.Frame) (w : Head)
    (h : v.pc ≠ .stop) :
    before (.read r l a (Spindle.Needle.tick v).2 w) (.read r l a v w) := by
  by_cases done : (Spindle.Needle.tick v).2.pc = .stop
  · left
    simp only [level,done,h,if_true,if_false]
    omega
  · right
    simp only [level,weight,done,h,if_false]
    exact ⟨rfl,Spindle.Needle.tick_lt v h⟩

theorem tick_lt {x y : Control} {k : ℕ} (go : tick x = some (k,y)) : before y x := by
  cases x with
  | halt => cases go
  | next r l s w =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;> left <;>
      simp only [level,List.length_cons,List.length_nil] <;> omega
  | invert | choose | restore | send =>
    simp only [tick] at go
    cases go
    right
    simp only [level,weight] <;> omega
  | keep =>
    simp only [tick] at go
    cases go
    right
    simp [level,weight]
  | latch =>
    simp only [tick] at go
    cases go
    left
    simp only [level]
    split <;> omega
  | read r l a v w =>
    by_cases h : v.pc = .stop
    · cases e : getBit v.data.ordered with
      | none =>
        simp only [tick,h,if_true,e] at go
        cases go
        left
        simp only [level,h,if_true]
        omega
      | some pair =>
        obtain ⟨b,q⟩ := pair
        have short := pop_short e
        cases a <;> simp only [tick,h,if_true,e,Bool.false_eq_true,if_false] at go <;>
          cases go <;> right <;> simp [level,weight,h] <;> omega
    · simp only [tick,h,if_false] at go
      cases go
      exact read_lt r l a v w h
  | rewind r l s w =>
    obtain ⟨pc,t,u,⟨xs,f⟩,d,e,z⟩ := s
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [before,level,weight,List.length_cons] <;> omega
  | output r l s w t =>
    obtain ⟨xs,f⟩ := w
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [before,level,weight,List.length_cons] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.read_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.tick_lt
