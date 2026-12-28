import URMStorageControlPick
import URMNeedleRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- At most nine heads. The selector latch uses separate NOT, AND
and OR steps. A stopped reader hands its ordered head directly to
the keep/discard loop. No instruction uses a counter or a length. -/
inductive Control where
  | next (r : Head) (l : Bool) (s : Spindle.State) (w : Head)
  | invert (r : Head) (l b : Bool) (s : Spindle.State) (w : Head)
  | choose (r : Head) (l b n : Bool) (s : Spindle.State) (w : Head)
  | latch (r : Head) (l b a : Bool) (s : Spindle.State) (w : Head)
  | read (r : Head) (l a : Bool) (v : Spindle.Needle.Frame) (w : Head)
  | keep (r : Head) (l b : Bool) (s : Spindle.State) (w : Head)
  | rewind (r : Head) (l : Bool) (s : Spindle.State) (w : Head)
  | restore (r : Head) (l b : Bool) (s : Spindle.State) (w : Head)
  | output (r : Head) (l : Bool) (s : Spindle.State) (w t : Head)
  | send (r : Head) (l b : Bool) (s : Spindle.State) (w t : Head)
  | halt (r : Head) (l : Bool) (s : Spindle.State) (w t : Head)

def entry : Node → Control
  | .next r l s w => .next r l s w
  | .reading r l a s w => .read r l a (Spindle.Needle.start s) w
  | .rewind r l s w => .rewind r l s w
  | .output r l s w t => .output r l s w t
  | .halt r l s w t => .halt r l s w t

def tick : Control → Option (ℕ × Control)
  | .next r l s w =>
    match getBit r with
    | none => some (1,.rewind r l s w)
    | some (b,q) => some (3,.invert q l b s w)
  | .invert r l b s w => some (1,.choose r l b (!l) s w)
  | .choose r l b n s w => some (1,.latch r l b (b && n) s w)
  | .latch r l b a s w => some (1,.read r (l || b) a (Spindle.Needle.start s) w)
  | .read r l a v w =>
    if v.pc = .stop then
      match getBit v.data.ordered with
      | none => some (1,.next r l (Spindle.restart v.data v.data.ordered) w)
      | some (b,q) =>
        let s := {v.data with ordered := q}
        if a then some (3,.keep r l b s w) else some (3,.read r l false ⟨.stop,s⟩ w)
    else
      let z := Spindle.Needle.tick v
      some (z.1,.read r l a z.2 w)
  | .keep r l b s w => some (2,.read r l true ⟨.stop,s⟩ (putBit b w))
  | .rewind r l s w =>
    match getBit s.saved with
    | none => some (1,.output r l s w ⟨[],[]⟩)
    | some (b,q) => some (3,.restore r l b {s with saved := q} w)
  | .restore r l b s w => some (2,.rewind r l {s with source := putBit b s.source} w)
  | .output r l s w t =>
    match getBit w with
    | none => some (1,.halt r l s w t)
    | some (b,q) => some (3,.send r l b s q t)
  | .send r l b s w t => some (2,.output r l s w (putBit b t))
  | .halt .. => none

/-- The same external meter as the grouped path. -/
inductive Trail : Control → ℕ → Control → ℕ → Prop where
  | stop (x p) : Trail x p x p
  | step {x y z : Control} {p q k : ℕ} (go : tick x = some (k,y))
      (tail : Trail y (p+k) z q) : Trail x p z q

theorem Trail.join {x y z : Control} {p q u : ℕ}
    (a : Trail x p y q) (b : Trail y q z u) : Trail x p z u := by
  induction a with
  | stop => exact b
  | step go _ ih => exact Trail.step go (ih b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.Trail.join
