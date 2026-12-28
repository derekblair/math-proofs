import URMExtentPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Dense Routing
open Memory.Frame (marks)
variable {m : ℕ}

/-- Project the final running charge in each branch of threaded.
Exactly one of the two walks is requested. Neither projection
takes the instruction count as an input. -/
def meter (n g : ℕ) (ns ms t input : List Bool) (force permit : Bus m)
    (k : Bus (m+1)) : (Bus (m+1) → ℕ) × (Bus m → ℕ) :=
  let h := HeadTape.screen g input false
  if h.1 then (fun _ => 0,fun _ => 0)
  else
    let u := Memory.Frame.spread ms ⟨[],[],0⟩
    let a := recover ns u.first t
    let c := play n m a.steps a.code h.2
    let y := c.out
    let s : Supply := ⟨c.clock,y.code,y.bank,u.cost+a.cost+c.cost⟩
    let w := y.result.out.value.data.objective
    (fun i => (runDown w k u.second s force permit i).2.paid,
     fun M => (runUp w k u.second s force permit M).2.paid)

theorem meter_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1))
    (len : x.tape.length = tapeBits n m x.steps) :
    meter n g (marks n) (marks m) x.tape x.input x.force x.permit k =
      (fun _ => increment n g x,fun _ => increment n g x) := by
  cases e : (HeadTape.screen g x.input false).1 with
  | true => simp only [meter,increment,e,if_true]
  | false =>
    simp only [meter,increment,e,Bool.false_eq_true,if_false,spread_zero,
      recover_eq x.tape len,play_eq,runDown_eq,runUp_eq,paid_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.meter_eq
