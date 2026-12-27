import URMForestSlots

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin

variable {b n m : ℕ} (s : Row b n m) (x y : Fin b)

theorem rank_le (i : Token b m) : (s.2.2.2.2 i).val ≤ b+m := by
  have h := Nat.le_of_lt_succ (s.2.2.2.2 i).isLt
  simpa only [Token,Fintype.card_sum,Fintype.card_fin] using h

theorem edge_le (take : Bool) (i : Fin (m+1)) :
    (ofLex (Edge.scores s x y take i)).1 ≤ b+(m+1) := by
  unfold Edge.scores Edge.appendOne
  cases (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m+1)).symm i with
  | inl e =>
    exact (rank_le s (.inr e)).trans (by omega)
  | inr e =>
    exact (min_le_left (vertexRank s x) (vertexRank s y)).trans
      ((rank_le s (.inl x)).trans (by omega))

/-- Run the full scan even when a separate matching guard fails.
This gives a data-independent charge for either edge decision. -/
def edgeTrial (take : Bool) :=
  let z := slots s.1 (Edge.covered s x y take) (onBag 0 (vertexRank s))
    (Edge.scores s x y take) (Edge.pairs s x y) (terminals n 0 s.1) (edge_le s x y take)
  let out : Option (URMForestLift.Reduction.Output.Entry b) := if Edge.Active s x y then
      if Edge.Permitted s x y take then z.value else none
    else if take then none else some ⟨n,m,s,1⟩
  (⟨out,z.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem edgeTrial_eq (take : Bool) :
    edgeTrial s x y take =
      ⟨Edge.branch s x y take,slotPrice b (b+(n+0)) (m+1)⟩ := by
  simp only [edgeTrial,slots_eq,Edge.branch]

def dropTrial :=
  let z := slots (Forget.clear x s.1) (Forget.clear x s.2.1) (onBag 0 (vertexRank s))
    (segment s) (Forget.pairs s x) (terminals n 1 s.1) (fun i => rank_le s (.inr i))
  let out : Option (URMForestLift.Reduction.Output.Entry b) := if s.1 x = true → s.2.1 x = true then z.value else none
  (⟨out,z.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem dropTrial_eq :
    dropTrial s x = ⟨Forget.branch s x,slotPrice b (b+(n+1)) m⟩ := by
  simp only [dropTrial,slots_eq,Forget.branch]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rank_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeTrial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropTrial_eq
