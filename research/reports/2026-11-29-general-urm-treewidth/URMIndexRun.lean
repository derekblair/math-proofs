import URMIndexStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Sequential
open OperandTape (Device meteredStep)
variable {w h n m : ℕ}

def advance (b : ℕ) : Device w h n m → Reading w h n m
  | (.down buf (false::false::s) l r saved a,f) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.actions w n m) [] [] u.value.rest
    through buf u.value.value (x.value.value.map (startTask h)) fun out =>
      (.up out x.value.rest l r saved ((a.pay 2 0 0 2).fields u x),f)
  | (.up child s l r saved a,f) => onReturn b child s a saved f (getPair ⟨l,r⟩)
  | z => (meteredStep b z,0)

theorem advance_agrees (b : ℕ) (z : Device w h n m) :
    Agrees (advance b z) (meteredStep b z) := by
  obtain ⟨state,f⟩ := z
  cases state with
  | invalid => exact ⟨rfl,Nat.zero_le _⟩
  | done => exact ⟨rfl,Nat.zero_le _⟩
  | up child s l r saved a => exact return_agrees b child s a saved f (getPair ⟨l,r⟩)
  | down buf s l r saved a =>
    rcases s with _ | ⟨i,s⟩
    · exact ⟨rfl,Nat.zero_le _⟩
    cases i with
    | true => exact ⟨rfl,Nat.zero_le _⟩
    | false =>
      rcases s with _ | ⟨j,s⟩
      · exact ⟨rfl,Nat.zero_le _⟩
      cases j with
      | true => exact ⟨rfl,Nat.zero_le _⟩
      | false =>
        simp only [advance,meteredStep]
        apply through_agrees

/-- Accumulate both prices on the same path through the description.
Only the state is fed to the next transition. -/
def sample (b : ℕ) : ℕ → Device w h n m → Reading w h n m
  | 0, z => ((z,0),0)
  | i+1, z =>
    let a := advance b z
    let r := sample b i a.1.1
    ((r.1.1,a.1.2+r.1.2),a.2+r.2)

theorem add_squares {a b u v : ℕ} (ha : u ≤ 15*a^2) (hb : v ≤ 15*b^2) :
    u+v ≤ 15*(a+b)^2 := by
  apply (Nat.add_le_add ha hb).trans
  rw [add_sq]
  omega

theorem sample_agrees (b i : ℕ) (z : Device w h n m) :
    Agrees (sample b i z) (JobTape.sample b i z) := by
  induction i generalizing z with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨state,fee⟩ := advance_agrees b z
    obtain ⟨state',fee'⟩ := ih (meteredStep b z).1
    simp only [Agrees,sample,JobTape.sample,state,state']
    exact ⟨rfl,add_squares fee fee'⟩

theorem sample_state (b i : ℕ) (z : Device w h n m) :
    (sample b i z).1.1 = OperandTape.march b i z := by
  rw [(sample_agrees b i z).1,JobTape.sample_state]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.advance_agrees
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.add_squares
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.sample_agrees
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.sample_state
