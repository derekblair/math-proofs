import URMHandoffPop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
variable {w h n m : ℕ} {α : Type}

/-- Stream a table into a consumer. It may decline the rest on
the first hit. The initial zero, if encountered, is the stop. -/
def visit (step : α → List Bool → Operand w h n m → Bool × α) :
    List Bool → α → α
  | true::s, a =>
    let p := pop w h n m s
    let z := step a p.key p.arg
    if z.1 then z.2 else visit step p.rest z.2
  | _, a => a
termination_by s _ => s.length
decreasing_by exact shorter w h n m s

def inspectRows (step : α → List Bool → Operand w h n m → Bool × α) :
    Entries w h n m → α → α
  | [], a => a
  | (k,x)::xs, a =>
    let z := step a k x
    if z.1 then z.2 else inspectRows step xs z.2

theorem visit_eq (step : α → List Bool → Operand w h n m → Bool × α)
    (s : List Bool) (a : α) :
    visit step s a = inspectRows step (IndexTape.drain w h n m s).rows a := by
  suffices ∀ d : ℕ, ∀ (t : List Bool) (b : α), t.length ≤ d →
      visit step t b = inspectRows step (IndexTape.drain w h n m t).rows b from
    this s.length s a le_rfl
  intro d
  induction d with
  | zero =>
    intro t b le
    cases t with
    | nil => rw [visit,IndexTape.drain,inspectRows]
    | cons y ys => simp at le
  | succ d ih =>
    intro t b le
    rcases t with _ | ⟨y,ys⟩
    · rw [visit,IndexTape.drain,inspectRows]
    cases y with
    | false => rw [visit,IndexTape.drain,inspectRows]
    | true =>
      have small := Nat.le_of_lt_succ ((shorter w h n m ys).trans_le le)
      have more (c : α) := ih _ c small
      rw [visit,drain_cons]
      simp only [inspectRows,more]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.visit_eq
