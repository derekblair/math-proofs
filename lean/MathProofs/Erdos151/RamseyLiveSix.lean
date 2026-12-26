import MathProofs.Erdos151.RamseyFourRestore

/-! The choice of reduction can depend on the four-clique. Only the
four-cliques failing both earlier pair tests need four small links. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}

theorem live_inside (G : SimpleGraph V) (U : Finset V) (x : V) :
    liveLink (inside G U) univ x ⊆ liveLink G univ x := by
  intro y m
  obtain ⟨j,no⟩ := mem_sdiff.mp m
  have e := (mem_neighbors.mp j).2
  refine mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,e.1⟩,?_⟩
  intro l
  apply no
  refine mem_filter.mpr ⟨mem_univ _,e,?_⟩
  rintro ⟨z,a,b⟩
  exact (mem_filter.mp l).2.2 ⟨z,a.1,b.1⟩

def FourSplitCondition (G : SimpleGraph V) : Prop :=
  ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Determined G Q →
    (∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ MissedIndependent G x y) ∨
    ∀ x ∈ Q, (liveLink G univ x).card ≤ 6

theorem FourSplitCondition.restrict (p : FourSplitCondition G) :
    FourSplitCondition (inside G U) := by
  intro Q q bad
  obtain ⟨host,sub⟩ := inside_four q
  rcases p Q host (fun d => bad (d.restrict sub)) with ⟨x,i,y,j,ne,sep⟩|low
  · exact Or.inl ⟨x,i,y,j,ne,sep.restrict (sub j)⟩
  exact Or.inr fun x i => (card_le_card (live_inside G U x)).trans (low x i)

theorem FourSplitCondition.reduce (p : FourSplitCondition G) : HasReduction G := by
  apply HasReduction.of_blocks
  intro U bad smaller
  unfold FourCliqueCondition at bad
  push Not at bad
  obtain ⟨Q,q,fail⟩ := bad
  have sub := (inside_four q).2
  by_cases pair : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ MissedIndependent (inside G U) x y
  · obtain ⟨x,i,y,j,ne,sep⟩ := pair
    obtain ⟨I,choice⟩ := LinkChoice.of_pair (q.1 i j ne) sep
    exact HasReduction.restore_block choice.block (smaller {x} x (sub i) (mem_singleton_self _))
  have localTest : FourSplitCondition (inside G U) := p.restrict
  have closed : FourSplit.Closed (inside G U) Q :=
    ⟨q,fail,(localTest Q q fail).resolve_left pair,
      fun x i y j ne sep => pair ⟨x,i,y,j,ne,sep⟩⟩
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < Q.card by rw [q.2]; decide)
  exact closed.restore (smaller Q x (sub i) i)

theorem bound_of_four_split (G : SimpleGraph V) (p : FourSplitCondition G) (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  p.reduce.transfer fun H _ hk => free_of_forces13 H hk h

/-- The degree bound only concerns vertices on undetermined four-cliques. -/
theorem bound_of_live_six (G : SimpleGraph V)
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Determined G Q →
      ∀ x ∈ Q, (liveLink G univ x).card ≤ 6) (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_of_four_split G (fun Q q bad => Or.inr (low Q q bad)) h

end Erdos151
