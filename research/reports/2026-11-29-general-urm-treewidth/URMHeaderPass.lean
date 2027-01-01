import URMDirectSourceHalfSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open Returns (Head putBit)
open TableTape.WidthBank (halve halve_eq passCost)
open KeyBits (tag tag_length)
open Source.Half (Route walk)

/-- The source never changes extent. Only the greatest number of
live destination bits matters, even when a push overwrites a stop. -/
theorem capacities {x y : Source.Half.State} (h : Route x y) :
    Spindle.cells y.src = Spindle.cells x.src ∧
    Spindle.cells y.dst = max (Spindle.cells x.dst) y.dst.live.length ∧
    x.dst.live.length ≤ y.dst.live.length := by
  induction h with
  | idle x => simp only [Spindle.cells]; omega
  | @next x v y step _ ih =>
    have single : Spindle.cells v.src = Spindle.cells x.src ∧
        Spindle.cells v.dst = max (Spindle.cells x.dst) v.dst.live.length ∧
        x.dst.live.length ≤ v.dst.live.length := by
      cases step <;> simp only [Spindle.cells,putBit,List.length_cons,List.length_tail] <;> omega
    omega

/-- The destination may be the input head itself on a later pass.
Insert the delimiter above its live suffix before making any pairs. -/
def divide (x y : Head) (p : ℕ) :=
  walk x.live x.free false (putBit false y) (p+2)

theorem division (n : ℕ) (s f : List Bool) (y : Head) (p : ℕ) :
    let x : Head := ⟨tag n s,f⟩
    let z := divide x y p
    Route ⟨.read false,x,putBit false y,p+2⟩ (Source.Half.finish z) ∧
      z.odd = decide (n%2 = 1) ∧ z.src.live = s ∧ z.dst.live = tag (n/2) y.live ∧
      z.paid = p+2+passCost n ∧ Spindle.cells z.src = Spindle.cells x ∧
      Spindle.cells z.dst = max (Spindle.cells y) (n/2+1+y.live.length) := by
  intro x z
  have path : Route ⟨.read false,x,putBit false y,p+2⟩ (Source.Half.finish z) :=
    Source.Half.follow n s f false (putBit false y) (p+2)
  have spec : Source.Half.view z = ⟨decide (n%2 = 1),s,tag (n/2) y.live,p+2+passCost n⟩ := by
    have eq : halve (tag n s) (putBit false y).live =
        ⟨decide (n%2 = 1),s,tag (n/2) y.live,passCost n⟩ := by
      simpa only [putBit,tag,zero_add] using halve_eq n 0 s y.live
    simp only [z,x,divide,Source.Half.walk_eq,eq]
  have out : z.dst.live = tag (n/2) y.live :=
    congrArg TableTape.WidthBank.Step.quotient spec
  obtain ⟨a,b,_⟩ := capacities path
  refine ⟨path,congrArg TableTape.WidthBank.Step.low spec,
    congrArg TableTape.WidthBank.Step.rest spec,out,
    congrArg TableTape.WidthBank.Step.cost spec,a,?_⟩
  change Spindle.cells z.dst = max (Spindle.cells (putBit false y)) z.dst.live.length at b
  rw [b,out,tag_length]
  simp only [Spindle.cells,putBit,List.length_tail,List.length_cons]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.capacities
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.division
