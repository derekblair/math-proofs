import URMDirectSourceHalf

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half
open Returns (Head putBit)
open Sequential.Serial.Ribbon
open KeyBits (tag)
open TableTape.WidthBank (halve halve_eq passCost)

def extent (x : State) := Spindle.cells x.src + Spindle.cells x.dst

/-- Only a quotient push can grow the two heads. A read leaves
the consumed bit on the free side. -/
theorem Move.growth {x y : State} (h : Move x y) :
    x.paid ≤ y.paid ∧ extent x ≤ extent y ∧
      extent y + x.dst.live.length ≤ extent x + y.dst.live.length := by
  cases h <;> simp only [extent,Spindle.cells,putBit,List.length_cons,List.length_tail] <;> omega

theorem Route.growth {x y : State} (h : Route x y) :
    x.paid ≤ y.paid ∧ extent x ≤ extent y ∧
      extent y + x.dst.live.length ≤ extent x + y.dst.live.length := by
  induction h with
  | idle => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | next step _ ih =>
    have h := step.growth
    omega

/-- Start with the quotient stop already in place. The source
can have any suffix and both heads can carry arbitrary stale bits.
The cost bound is exact at the end. At an interior cut at most
one new cell per quotient mark has been allocated. -/
theorem pass_bound (n : ℕ) (s f g : List Bool) :
    let x : State := ⟨.read false,⟨tag n s,f⟩,⟨[false],g⟩,0⟩
    let r := walk (tag n s) f false ⟨[false],g⟩ 0
    let y := finish r
    Route x y ∧ r.odd = decide (n%2 = 1) ∧ r.src.live = s ∧
      r.dst.live = tag (n/2) [] ∧ r.paid = passCost n ∧
      ∀ u, Route x u → Route u y →
        u.paid ≤ passCost n ∧ extent u ≤ extent x + n/2 := by
  intro x r y
  have tr : Route x y := follow n s f false ⟨[false],g⟩ 0
  have eq : view r = ⟨decide (n%2 = 1),s,tag (n/2) [],passCost n⟩ := by
    have e : halve (tag n s) [false] = ⟨decide (n%2 = 1),s,tag (n/2) [],passCost n⟩ := by
      simpa only [zero_add,tag] using halve_eq n 0 s []
    simp only [r,walk_eq,e,zero_add]
  have out := congrArg TableTape.WidthBank.Step.quotient eq
  have cost := congrArg TableTape.WidthBank.Step.cost eq
  change r.dst.live = tag (n/2) [] at out
  change r.paid = passCost n at cost
  refine ⟨tr,congrArg TableTape.WidthBank.Step.low eq,
    congrArg TableTape.WidthBank.Step.rest eq,out,cost,?_⟩
  intro u _ right
  have a := right.growth
  have b := tr.growth.2.2
  have sy : y.paid = passCost n := cost
  have len : y.dst.live.length = n/2+1 := by
    simp only [y,finish,out,KeyBits.tag_length,List.length_nil,add_zero]
  have one : x.dst.live.length = 1 := rfl
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.Move.growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.Route.growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.Half.pass_bound
