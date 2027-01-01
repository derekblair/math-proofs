import URMReloadRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Sequential (emit pull)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy)
open Routing (spanBits)

variable {α : Type} {h d : ℕ}
variable (test : α → List Bool → α × Output Bool)

/-- Thread the state returned by the admission test on both exits.
The stop and malformed-header exits do not touch the child heads. -/
def screen (h d : ℕ) (s : α) (acc : Tally (List Bool)) (work transfers : ℕ)
    (w : List Bool × ℕ) : α × Tally (List Bool) :=
  match w.1 with
  | [] => (s,⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2,acc.control+1⟩)
  | false::_ => (s,⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2+1,acc.control+2⟩)
  | true::xs =>
    let r := Sequential.pull (spanBits d h) xs
    let c := portCopy (List.ofFn r.value)
    let z := test s c.made
    let out := Offer.finish z.2.value (spanBits d h) c.kept acc.value
    (z.1,⟨out.stack,acc.gates+work+(z.2.gates+Offer.keepFee h d),
      acc.traffic+transfers+w.2+r.reads+1+out.writes,acc.control+3⟩)

def cycle (test : α → List Bool → α × Output Bool) (v : Bank d) (ok : Ready h v) (s : α) (acc : Tally (List Bool)) :
    α × Tally (List Bool) :=
  if go : v.2.1 = true then screen test h d s acc 0 0 (emit [] [false])
  else
    let z := roll v.1 v.2.2
    let r := reload h (v.1,z.value)
    let out := screen test h d s acc z.gates r.traffic (emit [] (true::payload v.2.2))
    cycle test r.value (ok.advance go).loaded out.1 out.2
termination_by remaining ok.1
decreasing_by exact reload_decreases ok go

variable (ref : List Bool → Output Bool) (same : ∀ s bits, (test s bits).2 = ref bits)

include same in
theorem screen_eq (h d : ℕ) (s : α) (acc : Tally (List Bool)) (work transfers : ℕ)
    (w : List Bool × ℕ) :
    (screen test h d s acc work transfers w).2 =
      Offer.screenPacket h d ref acc work transfers w := by
  obtain ⟨xs,n⟩ := w
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | false => rfl
    | true => simp only [screen,same,Offer.screenPacket,Offer.splitTest]

theorem cycle_eq (test : α → List Bool → α × Output Bool) (ref : List Bool → Output Bool)
    (same : ∀ s bits, (test s bits).2 = ref bits) (v : Bank d) (ok : Ready h v) (s : α) (acc : Tally (List Bool)) :
    (cycle test v ok s acc).2 = Offer.pumpPacket ref v ok acc := by
  rw [cycle,Offer.pumpPacket]
  by_cases go : v.2.1 = true
  · rw [dif_pos go,dif_pos go,screen_eq test ref same]
  · rw [dif_neg go,dif_neg go]
    simp only [screen_eq test ref same]
    exact cycle_eq test ref same _ (ok.advance go).loaded _ _
termination_by remaining ok.1
decreasing_by exact reload_decreases ok go

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.screen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.cycle_eq
