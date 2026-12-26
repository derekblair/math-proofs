import URMTemporary

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMTreewidth Finset
namespace Storage
variable {b : ℕ} {p : State b × Value Poly} {d : Fin b → Bool}

theorem neutral (h : Contribution p d 0 1) : Fits 1 0 p.2 := by
  obtain ⟨i,eq⟩ := h.factor
  refine ⟨by simp [h.score],?_⟩
  rw [eq]
  have small := mono_sign i 0
  simp only [pow_zero] at small
  rcases small with e|e <;> rw [e] <;> simp

theorem edge_bound (x y : Fin b) (r a : Bool) (w : ℤ) (u : State b) :
    Bounded 1 w.natAbs (edge Polynomial.X x y r a w u) := by
  intro p hp
  rcases edge_contribution Polynomial.X x y r a w u hp with ⟨_,h⟩|⟨_,_,_,h⟩
  · exact ⟨by simp [h.score],(neutral h).2⟩
  · obtain ⟨i,eq⟩ := h.factor
    refine ⟨by simp [h.score],?_⟩
    rw [eq]
    have small := mono_sign i 1
    simp only [pow_one] at small
    rcases small with e|e <;> rw [e] <;> simp

def price (t : Tree b) := edgeCost (fun _ _ w => w.natAbs) t

/-- Uniform bounds before collecting at the last node. The two
multiplications of a join are nested in the same order as bindRows. -/
theorem raw (t : Tree b) :
    Bounded (total (fun _ => 1) t) (total price t)
      (incoming (compile Polynomial.X t)) := by
  induction t with
  | empty =>
    intro p hp
    rw [compile,incoming,List.mem_singleton] at hp
    subst p
    simp [Fits,total]
  | add x t ih =>
    have child := collect_bound ih
    rw [← table_incoming] at child
    rw [total,total,compile,incoming]
    exact Storage.bind (E := 1) (U := 0) (g := introduce x) child
      (fun u _ hp => neutral (intro_contribution _ u hp))
  | drop x t ih =>
    have child := collect_bound ih
    rw [← table_incoming] at child
    rw [total,total,compile,incoming]
    exact Storage.bind (E := 1) (U := 0) (g := forget x) child
      (fun u _ hp => neutral (drop_contribution _ u hp))
  | edge x y r a w t ih =>
    have child := collect_bound ih
    rw [← table_incoming] at child
    rw [total,total,compile,incoming]
    exact Storage.bind child (edge_bound x y r a w)
  | join l r hl hr =>
    have left := collect_bound hl
    have right := collect_bound hr
    rw [← table_incoming] at left right
    rw [total,total,compile,incoming,add_assoc,add_assoc (total price l)]
    exact Storage.bind (g := fun u => bindRows (table (compile Polynomial.X r)) (join u)) left
      (fun u => Storage.bind (E := 1) (U := 0) (g := join u) right
        (fun v _ hp => neutral (join_contribution u v hp).2))

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

theorem price_bound (a : Input V) (h : td.SubtreeValid G t) (f : V → Fin (t+1))
    (B : ℕ) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    total price (schedule a td f) < 2^(Nat.log 2 td.introEdges.card + 1 + B) := by
  unfold price
  rw [schedule_edges a _ h]
  have le : (∑ e ∈ td.introEdges, (a.weight e).natAbs) ≤ td.introEdges.card * 2^B := by
    simpa using (sum_le_sum hw :
      (∑ e ∈ td.introEdges, (a.weight e).natAbs) ≤ ∑ _e ∈ td.introEdges, 2^B)
  exact le.trans_lt (scaled_power _ _)

/-- The same rectangular storage works for raw and partially collected
rows, even for an entry that never survives a later comparison. -/
theorem temporary (a : Input V) (h : td.SubtreeValid G t) (f : V → Fin (t+1))
    (B : ℕ) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (i : ℕ) (p : State (t+1) × Value Poly) :
    let xs := incoming (compile (Polynomial.X : Poly) (schedule a td f))
    p ∈ xs ∨ p ∈ collect (xs.drop i) →
      p.2.1.natAbs < 2^(Nat.log 2 td.introEdges.card + 1 + B) ∧
      p.2.2.natDegree ≤ td.nodeCount ∧
      ∀ k, (p.2.2.coeff k).natAbs <
        2^(attemptBits (t+1) + (branchBits (t+1)*td.nodeCount + 1)) := by
  intro xs hp
  have entries := raw (schedule a td f)
  have fit := hp.elim (entries p) (suffix entries i p)
  refine ⟨fit.1.trans_lt (price_bound a h f B hw),?_,?_⟩
  · simpa only [schedule_nodes] using fit.2
  · intro k
    rcases hp with hi|hi
    · have le := term_coefficient (incoming_cost (Polynomial.X : Poly) (schedule a td f) p hi) k
      rw [budget,schedule_nodes] at le
      apply (le.trans_lt (history_power _ _)).trans_le
      exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    · exact partial_bits a td f i p hi k

end Storage
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.neutral
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.edge_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.price_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Storage.temporary
