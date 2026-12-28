import URMExtentPlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing Dense
open Memory.Frame (marks)
variable {m : ℕ}

/-- No instruction count is passed in. Guard rejection does not
touch the program. On success the initial solve uses the recovered
clock, and each probe receives the clock returned by that solve. -/
def launch (n g : ℕ) (ns ms t input : List Bool) (force permit : Bus m)
    (k : Bus (m+1)) : Pulse.Session n m :=
  let h := HeadTape.screen g input false
  if h.1 then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨⟨y,g⟩,w.1,t,g,w.2⟩,none⟩
  else
    let a := recover ns ms t
    let c := play n m a.steps a.code h.2
    let y := c.out
    let z := y.result
    let p : Test m := fun q d =>
      (probe c.clock y.code y.bank z.out.value.data.objective k q d).1.test
    let v : Maps m :=
      ⟨fun i => start z (downward p force permit i).result,
       fun M => start z (upward p force permit M).result⟩
    ⟨⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩,some v⟩

theorem launch_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1))
    (len : x.tape.length = tapeBits n m x.steps) :
    launch n g (marks n) (marks m) x.tape x.input x.force x.permit k =
      Serial.session n g x k := by
  simp only [launch,Serial.session,recover_eq x.tape len,play_eq,probe_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.launch_eq
