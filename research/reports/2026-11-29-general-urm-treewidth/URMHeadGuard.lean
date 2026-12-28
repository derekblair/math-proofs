import URMHeadPrice
import URMSequentialInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

/-- Fold the guard into one flag while exposing the bank.
A rejection still consumes the entire guard. -/
def screen : ℕ → List Bool → Bool → Bool × List Bool
  | 0, s, bad => (bad,s)
  | g+1, s, bad => screen g s.tail (bad || s.headD false)

theorem screen_eq (g : ℕ) (s : List Bool) (bad : Bool) :
    screen g s bad = (bad || (anySet g (pull g s).value).value,(pull g s).rest) := by
  induction g generalizing s bad with
  | zero => cases bad <;> rfl
  | succ g ih =>
    simp only [screen,ih,pull,anySet,Fin.cases_zero,Fin.cases_succ,Bool.or_assoc]

theorem screen_start (g : ℕ) (s : List Bool) :
    screen g s false = ((anySet g (pull g s).value).value,(pull g s).rest) := by
  rw [screen_eq]
  cases (anySet g (pull g s).value).value <;> rfl

def checked (n m r g : ℕ) (t s : List Bool) : Result n m :=
  let h := screen g s false
  if h.1 then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨y,g⟩,w.1,t,g,w.2⟩
  else
    let z := (replay n m r t h.2).result
    ⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩

theorem checked_eq (n m r g : ℕ) (t s : List Bool) :
    checked n m r g t s = guarded n m r g t s := by
  have reads : (pull g s).reads = g := read_size (raw g) s
  simp only [checked,guarded,screen_start,replay_eq,reads,anySet_gates]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.screen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.screen_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.checked_eq
