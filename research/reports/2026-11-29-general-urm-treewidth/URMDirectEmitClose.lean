import URMDirectEmitPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker.Template
variable {b : ℕ}

/-- Combine the nested writer path and the five turns at a node.
During emission the live archive is idle. During closing the allowance
uses the actual free lengths returned by emission. -/
def nested (a : Archive) (z : Bank) : Route := fun f g high =>
  ∃ u i, Path fresh (loadBank fresh f) z u i ∧ legsTo a z u g ∧
    high = max (a.bits.length+i) (settleCells a z+u.size)

theorem nested_paid {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) (writes : Writes step) :
    Paid a (settle a (step fresh) []).2 (nested a (step fresh)) := by
  obtain ⟨mono,growth,space⟩ := bank_budget fits a
  refine ⟨mono,?_⟩
  intro seed f ok
  obtain ⟨u,i,path,extent,fee⟩ := emit_path writes f
  obtain ⟨g,legs,bound⟩ := carry_bank fits a u
  have live : a.bits.length ≤ settleCells a (step fresh) := by
    simp only [settleCells]
    omega
  refine ⟨g,max (a.bits.length+i) (settleCells a (step fresh)+u.size),
    ⟨u,i,path,legs,rfl⟩,?_,?_⟩
  all_goals simp only [Funded] at ok ⊢ <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.nested_paid
