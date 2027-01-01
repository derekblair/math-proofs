import URMSerialBudget
import URMPulseUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Dense Routing
variable {m : ℕ}

/-- Only the successful guard enters the arithmetic loops. -/
def session (n g : ℕ) (x : Streams m) (k : Bus (m+1)) : Pulse.Session n m :=
  let h := HeadTape.screen g x.input false
  if h.1 then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨⟨y,g⟩,w.1,x.tape,g,w.2⟩,none⟩
  else
    let y := replay n m x.steps x.tape h.2
    let z := y.result
    let p : Test m := fun q d =>
      (trial n m x.steps y.code y.bank z.out.value.data.objective k q d).test
    let v : Maps m :=
      ⟨fun i => start z (downward p x.force x.permit i).result,
       fun M => start z (upward p x.force x.permit M).result⟩
    ⟨⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩,some v⟩

theorem session_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    session n g x k = Pulse.session n g x k := by
  simp only [session,Pulse.session,replay_eq,HeadTape.replay_eq,trial_eq,HeadTape.trial_eq,
    downward_eq,upward_eq,Pulse.downward_eq,Pulse.upward_eq]

theorem walk_lower (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    let z := Pulse.walkBits n g x k
    (∀ i, extra n m x.steps (downFee m) ≤ 15*(z.unrank i).out.gates) ∧
    (∀ M, extra n m x.steps (upFee m) ≤ 15*(z.rank M).out.gates) := by
  rw [Pulse.walkBits_eq,HeadTape.index,HeadTape.navigate_eq]
  exact maps_lower _ _ _ _ _ _ _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.session_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.walk_lower
