import URMHandoffStop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
variable {w h n m : ℕ}

/-- A potential on the completed stack. It is charged at the
writer's stop, whether the consumer needs all the rows or not.
This observation never supplies data to a transition. -/
def reserve (w h n m : ℕ) : List Bool → ℕ
  | [] => 0
  | false::_ => 3
  | true::s =>
    let p := pop w h n m s
    p.toll + reserve w h n m p.rest
termination_by s => s.length
decreasing_by exact shorter w h n m s

theorem reserve_spec (w h n m : ℕ) (s : List Bool) :
    let r := IndexTape.drain w h n m s
    reserve w h n m s = r.cost ∧ 2*argWidth w h n m*r.rows.length ≤ r.cost := by
  suffices ∀ d : ℕ, ∀ t : List Bool, t.length ≤ d →
      let r := IndexTape.drain w h n m t
      reserve w h n m t = r.cost ∧ 2*argWidth w h n m*r.rows.length ≤ r.cost from
    this s.length s le_rfl
  intro d
  induction d with
  | zero =>
    intro t le
    cases t with
    | nil => simp [reserve,IndexTape.drain]
    | cons y ys => simp at le
  | succ d ih =>
    intro t le
    rcases t with _ | ⟨y,ys⟩
    · simp [reserve,IndexTape.drain]
    cases y with
    | false => simp [reserve,IndexTape.drain]
    | true =>
      have small := Nat.le_of_lt_succ ((shorter w h n m ys).trans_le le)
      obtain ⟨eq,more⟩ := ih _ small
      have pay := ports_le w h n m ys
      simp only [drain_cons,reserve,eq,List.length_cons,Nat.mul_succ]
      exact ⟨rfl,by omega⟩

/-- One extra copy for writes and moves into the operand bank,
even if the terminal search stops at an earlier match. -/
theorem prefix_ports (s : List Bool) (xs ys : Entries w h n m)
    (eq : (IndexTape.drain w h n m s).rows = xs ++ ys) :
    2*argWidth w h n m*xs.length ≤ reserve w h n m s := by
  obtain ⟨same,le⟩ := reserve_spec w h n m s
  rw [eq,List.length_append,Nat.mul_add] at le
  rw [same]
  omega

def price (z : IndexTape.Store w h n m) := z.cost + reserve w h n m z.bits

theorem price_eq (z : IndexTape.Store w h n m) (c : ℕ) :
    price z = (IndexTape.release z c).cost := by
  simp only [price,(reserve_spec w h n m z.bits).1,IndexTape.release]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.reserve_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.prefix_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.price_eq
