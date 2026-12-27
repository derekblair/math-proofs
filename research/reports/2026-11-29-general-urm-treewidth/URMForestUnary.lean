import URMForestFeed
import URMForestTrialCost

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

theorem vertex_fit (i : Fin b) :
    vertexRank s i < 2^slotDepth b (b+(n+0)) (m+1) :=
  (rank_le s (.inl i)).trans_lt
    ((show b+m ≤ b+(m+1) by omega).trans_lt (fits_word b (b+(n+0)) (m+1)))

def edgeScan (take : Bool) (c : Fin b → Bool) :=
  feed s.1 c (onBag 0 (vertexRank s)) (Edge.scores s x y take)
    (Edge.pairs s x y) (terminals n 0 s.1)
    (edgeWords s x y take (slotDepth b (b+(n+0)) (m+1)))
    (edgeWords_spec s x y take _ (vertex_fit s x) (vertex_fit s y)) (edge_le s x y take)

theorem edgeScan_eq (take : Bool) (c : Fin b → Bool) :
    edgeScan s x y take c =
      ⟨scanSlots s.1 c (onBag 0 (vertexRank s)) (Edge.scores s x y take)
        (Edge.pairs s x y) (terminals n 0 s.1),
        slotPrice b (b+(n+0)) (m+1) + edgeWordsPrice m (slotDepth b (b+(n+0)) (m+1))⟩ := by
  unfold edgeScan
  rw [feed_eq,edgeWords_gates]
  exact onBag_le (n := n) (k := 0) (m := m+1) (vertexRank s)
    (fun i => (rank_le s (.inl i)).trans (by omega))

/-- Keep the inactive skip distinct from a failed matching guard.
Charge the score, guard, scan and sign even on a rejection. -/
def edgeTrial (take : Bool) :=
  let g := edgeGuard s x y take (slotDepth b (b+(n+0)) (m+1))
  let z := edgeScan s x y take g.value.2.2
  let out : Option (URMForestLift.Reduction.Output.Entry b) := if g.value.1 then
      if g.value.2.1 then z.value else none
    else if take then none else some ⟨n,m,s,1⟩
  (⟨out,z.gates+g.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem edgeTrial_eq (take : Bool) :
    edgeTrial s x y take = ⟨Edge.branch s x y take,edgeCost b (b+(n+0)) m⟩ := by
  obtain ⟨active,allowed,cover⟩ := edgeGuard_spec s x y take
    (slotDepth b (b+(n+0)) (m+1)) (vertex_fit s x) (vertex_fit s y)
  simp only [edgeTrial,active,allowed,cover,edgeScan_eq,edgeGuard_gates,Edge.branch,edgeCost]

def dropScan :=
  let d := slotDepth b (b+(n+1)) m
  let f := fun i : Fin m => (s.2.2.2.2 (.inr i)).val
  feed (Forget.clear x s.1) (Forget.clear x s.2.1) (onBag 0 (vertexRank s))
    (segment s) (Forget.pairs s x) (terminals n 1 s.1)
    (copyWords d f s.2.2.2.1) (copyWords_spec d f s.2.2.2.1) (fun i => rank_le s (.inr i))

theorem dropScan_eq :
    dropScan s x =
      ⟨scanSlots (Forget.clear x s.1) (Forget.clear x s.2.1) (onBag 0 (vertexRank s))
        (segment s) (Forget.pairs s x) (terminals n 1 s.1),slotPrice b (b+(n+1)) m + m⟩ := by
  simp only [dropScan]
  rw [feed_eq,copyWords_gates]
  exact onBag_le (n := n) (k := 1) (m := m) (vertexRank s) (fun i => rank_le s (.inl i))

def dropTrial :=
  let g := dropGuard s x
  let z := dropScan s x
  (⟨if g.value then z.value else none,z.gates+g.gates⟩ :
    Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem dropTrial_eq :
    dropTrial s x = ⟨Forget.branch s x,dropCost b (b+(n+1)) m⟩ := by
  simp only [dropTrial,dropScan_eq,dropGuard_iff,dropGuard_gates,Forget.branch,dropCost]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rank_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edge_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.vertex_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeScan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeTrial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropScan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropTrial_eq
