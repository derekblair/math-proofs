import URMRelayExpand
import URMRoomPick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

def physical : Control → ℕ
  | .next r _ s w | .invert r _ _ s w | .choose r _ _ _ s w | .latch r _ _ _ s w
  | .keep r _ _ s w | .rewind r _ s w | .restore r _ _ s w =>
    cells r+Spindle.footprint s+cells w
  | .read r _ _ v w => cells r+Spindle.footprint v.data+cells w
  | .output r _ s w t | .send r _ _ s w t | .halt r _ s w t =>
    cells r+Spindle.footprint s+cells w+cells t

theorem reader_space (v : Spindle.Needle.Frame) :
    Spindle.footprint v.data ≤ Spindle.footprint (Spindle.Needle.tick v).2.data := by
  obtain ⟨p,s,⟨t,g⟩,⟨r,f⟩,w,k,⟨u,l⟩,y⟩ := v
  cases p with
  | stop => exact le_rfl
  | clock =>
    cases t <;> simp only [Spindle.Needle.tick,getBit,Spindle.footprint,cells,List.length_cons] <;>
      omega
  | read =>
    cases r <;> simp only [Spindle.Needle.tick,getBit,Spindle.footprint,cells,List.length_cons] <;>
      omega
  | deliver =>
    cases u <;> simp only [Spindle.Needle.tick,getBit,Spindle.footprint,cells,List.length_cons] <;>
      omega
  | renew | save | hold | send =>
    simp only [Spindle.Needle.tick,putBit,Spindle.footprint,cells,List.length_cons,List.length_tail] <;>
      omega

/-- The peak includes the free regions. A pop keeps its cell,
a push may grow the head and a clock exchange only permutes roles. -/
theorem mono {x y : Control} {k : ℕ} (go : tick x = some (k,y)) :
    physical x ≤ physical y := by
  cases x with
  | halt => cases go
  | next r l s w =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [physical,cells,List.length_cons] <;> omega
  | invert | choose =>
    simp only [tick] at go
    cases go
    exact le_rfl
  | latch r l b a s w =>
    simp only [tick] at go
    cases go
    cases e : s.phase <;> simp [physical,Spindle.Needle.start,e]
  | keep | restore | send =>
    simp only [tick] at go
    cases go
    simp only [physical,Spindle.footprint,cells,putBit,List.length_cons,List.length_tail] <;> omega
  | read r l a v w =>
    by_cases h : v.pc = .stop
    · cases e : getBit v.data.ordered with
      | none =>
        simp only [tick,h,if_true,e] at go
        cases go
        simp only [physical,Spindle.restart,Spindle.footprint]
        omega
      | some pair =>
        obtain ⟨b,q⟩ := pair
        have eq := (Room.pop e).1
        cases a <;> simp only [tick,h,if_true,e,Bool.false_eq_true,if_false] at go <;>
          cases go <;> simp [physical,Spindle.footprint,eq]
    · simp only [tick,h,if_false] at go
      cases go
      exact Nat.add_le_add_right (Nat.add_le_add_left (reader_space v) _) _
  | rewind r l s w =>
    obtain ⟨pc,t,u,⟨xs,f⟩,d,e,z⟩ := s
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [physical,Spindle.footprint,cells,List.length_cons,List.length_nil] <;> omega
  | output r l s w t =>
    obtain ⟨xs,f⟩ := w
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [physical,cells,List.length_cons] <;> omega

def after : ℕ → Control → Control
  | 0, x => x
  | j+1, x =>
    match tick x with
    | none => x
    | some (_,y) => after j y

theorem Trail.space {x y : Control} {p q : ℕ} (tr : Trail x p y q)
    (stop : tick y = none) (j : ℕ) : physical (after j x) ≤ physical y := by
  revert stop j
  induction tr with
  | stop =>
    intro h j
    cases j <;> simp [after,h]
  | step go _ ih =>
    intro h j
    cases j with
    | zero => exact (mono go).trans (ih h 0)
    | succ j =>
      rw [after,go]
      exact ih h j

theorem pick_prefix {L d : ℕ} {v : Pack} {s : List Bool}
    (h : Room.Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs f : List Bool) (j : ℕ) :
    physical (after j (entry (beginPick xs f v))) ≤ xs.length+f.length+2*L+6*d :=
  ((select_path xs f v).space rfl j).trans
    (Room.pick_prefix h ok xs f (capture_path xs f v))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.reader_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.Trail.space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.pick_prefix
