import MathProofs.Erdos151.CliqueSpokes

/-! Choose a vertex in an induced subgraph until the pair reduction
applies. The local hypothesis below is hereditary, but the elimination
theorem itself allows different choices in different subgraphs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {U Q : Finset V} {x y : V}

def PairOrLink (G : SimpleGraph V) : Prop :=
  ∀ Q : Finset V, G.IsNClique 4 Q → Determined G Q ∨
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ MissedIndependent G x y

theorem Determined.restrict (p : Determined G Q) (sub : Q ⊆ U) :
    Determined (inside G U) Q := by
  obtain ⟨x,i,y,j,ne,force⟩ := p
  exact ⟨x,i,y,j,ne,fun z m w a b zw => ⟨force z m w a.1 b.1 zw,sub m,a.2.2⟩⟩

theorem MissedIndependent.restrict (p : MissedIndependent G x y) (j : y ∈ U) :
    MissedIndependent (inside G U) x y := by
  intro u v a b c d e
  exact p u v a.1 b.1 (fun f => c ⟨f,j,a.2.2⟩) (fun f => d ⟨f,j,b.2.2⟩) e.1

theorem inside_four (q : (inside G U).IsNClique 4 Q) : G.IsNClique 4 Q ∧ Q ⊆ U := by
  refine ⟨⟨fun _ i _ j ne => (q.1 i j ne).1,q.2⟩,?_⟩
  intro x i
  obtain ⟨y,j,ne⟩ := exists_mem_ne (show 1 < Q.card by rw [q.2]; decide) x
  exact (q.1 i j ne.symm).2.1

variable [Fintype V]

/-- Isolate any nonempty part of the vertices still in use. The
recursive result is on the same type, so the ambient order is unchanged. -/
theorem HasReduction.of_blocks
    (step : ∀ U : Finset V, ¬ FourCliqueCondition (inside G U) →
      (∀ D : Finset V, ∀ x ∈ U, x ∈ D →
        HasReduction (inside (inside G U) (univ \ D))) → HasReduction (inside G U)) :
    HasReduction G := by
  by_contra bad
  have full : inside G univ = G :=
    le_antisymm inside_le (fun _ _ e => ⟨e,mem_univ _,mem_univ _⟩)
  have base : ¬ HasReduction (inside G univ) := by rw [full]; exact bad
  obtain ⟨U,_,minimal⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S : Finset V => ¬ HasReduction (inside G S)) univ base
  apply minimal.1
  apply step U (fun p => minimal.1 p.reduce)
  intro D x i j
  have eq : inside (inside G U) (univ \ D) = inside G (U \ D) := by
    apply le_antisymm
    · intro u v e
      exact ⟨e.1.1,mem_sdiff.mpr ⟨e.1.2.1,(mem_sdiff.mp e.2.1).2⟩,
        mem_sdiff.mpr ⟨e.1.2.2,(mem_sdiff.mp e.2.2).2⟩⟩
    intro u v e
    obtain ⟨a,m⟩ := mem_sdiff.mp e.2.1
    obtain ⟨b,n⟩ := mem_sdiff.mp e.2.2
    exact ⟨⟨e.1,a,b⟩,mem_sdiff.mpr ⟨mem_univ _,m⟩,mem_sdiff.mpr ⟨mem_univ _,n⟩⟩
  rw [eq]
  by_contra fail
  have sub : U ⊆ U \ D := minimal.2 fail sdiff_subset
  exact (mem_sdiff.mp (sub i)).2 j

theorem HasReduction.of_induced
    (step : ∀ U : Finset V, ¬ FourCliqueCondition (inside G U) →
      ∃ x ∈ U, ∃ I, LinkChoice (inside G U) x I) : HasReduction G := by
  apply HasReduction.of_blocks
  intro U bad smaller
  obtain ⟨x,i,I,choice⟩ := step U bad
  exact HasReduction.restore_block choice.block (smaller {x} x i (mem_singleton_self _))

theorem PairOrLink.reduce (p : PairOrLink G) : HasReduction G := by
  apply HasReduction.of_induced
  intro U bad
  unfold FourCliqueCondition at bad
  push Not at bad
  obtain ⟨Q,q,fail⟩ := bad
  obtain ⟨host,sub⟩ := inside_four q
  rcases p Q host with good | ⟨x,i,y,j,ne,sep⟩
  · exact (fail (good.restrict sub)).elim
  exact ⟨x,sub i,LinkChoice.of_pair (q.1 i j ne) (sep.restrict (sub j))⟩

end Erdos151
