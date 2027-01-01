import URMHandoffBranches

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector OperandTape
variable {w h n m : ℕ}

/-- Restoring the waiting block exposes the last operand first.
Write it onto a second stack, with a one on top of each word. -/
def packed : List (Operand w h n m) → List Bool
  | [] => []
  | x::xs => true::(Sequential.record (argLayout w h n m) x ++ packed xs)

structure Stack where
  bits : List Bool
  pos : Head
  cost : ℕ

def recover (w h n m : ℕ) : List Bool → List Bool → List Bool → ℕ → Stack
  | [], r, a, c => ⟨a,⟨[],r⟩,c⟩
  | false::l, r, a, c => ⟨a,⟨l,false::r⟩,c+3⟩
  | true::l, r, a, c =>
    let z := getWord (argWidth w h n m) l (true::r) [] (c+3)
    let p := argLayout w h n m
    let x := (Sequential.fetch p z.bits).value
    let t := Sequential.emit a (Sequential.record p x)
    recover w h n m z.pos.live z.pos.free (true::t.1) z.cost
termination_by l _ _ _ => l.length
decreasing_by
  exact Nat.lt_succ_of_le (getWord_shorter (argWidth w h n m) l (true::r) [] (c+3))

def flatten (v : Restored w h n m) : Stack := ⟨packed v.args,v.pos,v.cost⟩

theorem recover_eq (l r : List Bool) (a : List (Operand w h n m)) (c : ℕ) :
    recover w h n m l r (packed a) c = flatten (OperandTape.restore w h n m l r a c) := by
  suffices ∀ d : ℕ, ∀ (s t : List Bool) (v : List (Operand w h n m)) (u : ℕ),
      s.length ≤ d → recover w h n m s t (packed v) u = flatten (OperandTape.restore w h n m s t v u) from
    this l.length l r a c le_rfl
  intro d
  induction d with
  | zero =>
    intro s t v u le
    cases s with
    | nil => rw [recover,OperandTape.restore] <;> rfl
    | cons x s => simp at le
  | succ d ih =>
    intro s t v u le
    rcases s with _ | ⟨x,s⟩
    · rw [recover,OperandTape.restore] <;> rfl
    cases x with
    | false => rw [recover,OperandTape.restore] <;> rfl
    | true =>
      let z := getWord (argWidth w h n m) s (true::t) [] (u+3)
      let y := (Sequential.fetch (argLayout w h n m) z.bits).value
      have len : z.pos.live.length ≤ d :=
        (getWord_shorter (argWidth w h n m) s (true::t) [] (u+3)).trans (Nat.le_of_succ_le_succ le)
      have more := ih _ z.pos.free (y::v) z.cost len
      rw [recover,OperandTape.restore]
      simp only [Sequential.emit_spec]
      exact more

theorem recover_empty (w h n m : ℕ) (s t : List Bool) :
    recover w h n m s t [] 0 = flatten (OperandTape.restore w h n m s t [] 0) :=
  recover_eq s t ([] : List (Operand w h n m)) 0

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.recover_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.recover_empty
