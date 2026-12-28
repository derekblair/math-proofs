import URMPulseSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Dense Routing
variable {m : ℕ}

structure Session (n m : ℕ) where
  answer : Result n m
  maps : Option (Maps m)

/-- The answer and the walk share the one initial evaluation.
The start operations on each projection put its counters into the
bill for that direction. They do not interpret the program again. -/
def session (n g : ℕ) (x : Streams m) (k : Bus (m+1)) : Session n m :=
  let h := HeadTape.screen g x.input false
  if h.1 then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨⟨y,g⟩,w.1,x.tape,g,w.2⟩,none⟩
  else
    let y := HeadTape.replay n m x.steps x.tape h.2
    let z := y.result
    let p : Test m := fun q d =>
      (HeadTape.trial n m x.steps y.code y.bank z.out.value.data.objective k q d).test
    let v : Maps m :=
      ⟨fun i => start z (downward p x.force x.permit i).result,
       fun M => start z (upward p x.force x.permit M).result⟩
    ⟨⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩,some v⟩

theorem session_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    session n g x k =
      ⟨HeadTape.solve n g x,if (HeadTape.screen g x.input false).1 then none
        else some (walkBits n g x k)⟩ := by
  cases h : (HeadTape.screen g x.input false).1 <;>
    simp only [session,HeadTape.solve,HeadTape.checked,walkBits,h,Bool.false_eq_true,
      if_false,if_true]

theorem session_live (n g : ℕ) (x : Streams m) (k : Bus (m+1))
    (h : (session n g x k).answer.out.value.live = true) :
    (session n g x k).maps = some (walkBits n g x k) := by
  cases e : (HeadTape.screen g x.input false).1 <;>
    simp [session_eq,HeadTape.solve,HeadTape.checked,e] at h ⊢

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.session_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.session_live
