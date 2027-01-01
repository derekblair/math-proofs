import MathProofs.Erdos151.CliqueReduction

/-! Restore a set of vertices by edges that stay lone even when
all original edges away from the set are present. The graph away
from the set may already have been reduced. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G H : SimpleGraph V} {Q : Finset V} {R : V → V → Prop}

/-- Only edges of G incident to Q are tested for selection by R. -/
structure BlockChoice (G : SimpleGraph V) (Q : Finset V) (R : V → V → Prop) : Prop where
  swap : ∀ ⦃x y⦄, R x y → R y x
  safe : ∀ ⦃x y z⦄, x ∈ Q → G.Adj x y → G.Adj x z → G.Adj y z →
    R x y → R x z → (R y z ∨ (y ∉ Q ∧ z ∉ Q)) → False
  hit : ∀ C : Finset V, 2 ≤ C.card → G.IsClique (C : Set V) →
    (∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C) → ∀ x ∈ C, x ∈ Q →
      ∃ u ∈ C, u ∈ Q ∧ ∃ v ∈ C, G.Adj u v ∧ R u v

def BlockChoice.restore (choice : BlockChoice G Q R) (H : SimpleGraph V) : SimpleGraph V where
  Adj u v := H.Adj u v ∨ G.Adj u v ∧ (u ∈ Q ∨ v ∈ Q) ∧ R u v
  symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm
    (fun a => ⟨a.1.symm,a.2.1.symm,choice.swap a.2.2⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.1.ne rfl)⟩

theorem HasReduction.restore_block [Fintype V] (choice : BlockChoice G Q R)
    (off : HasReduction (inside G (univ \ Q))) : HasReduction G := by
  obtain ⟨H,sub,hk,keep⟩ := off
  let F := choice.restore H
  have inc : F ≤ G := fun _ _ e => e.elim (fun a => (sub a).1) And.left
  have old {u v} (e : H.Adj u v) : F.Adj u v := Or.inl e
  have selected {u v} (i : u ∈ Q) (e : F.Adj u v) : R u v :=
    (e.resolve_left fun h => (mem_sdiff.mp (sub h).2.1).2 i).2.2
  have lone {u v} (i : u ∈ Q) (e : F.Adj u v) : Lone F u v := by
    refine ⟨e,?_⟩
    rintro ⟨z,a,b⟩
    apply choice.safe i (inc e) (inc a) (inc b) (selected i e) (selected i a)
    rcases b with h|h
    · exact Or.inr ⟨(mem_sdiff.mp (sub h).2.1).2,(mem_sdiff.mp (sub h).2.2).2⟩
    exact Or.inl h.2.2
  have away {u v} (i : u ∉ Q) (j : v ∉ Q) (e : F.Adj u v) : H.Adj u v :=
    e.resolve_right fun a => a.2.1.elim i j
  refine ⟨F,inc,?_,?_⟩
  · intro T q
    have out {x} (i : x ∈ T) : x ∉ Q := by
      intro m
      obtain ⟨u,a,v,b,ne⟩ := one_lt_card.mp
        (show 1 < (T.erase x).card by rw [card_erase_of_mem i,q.2]; decide)
      obtain ⟨ux,j⟩ := mem_erase.mp a
      obtain ⟨vx,k⟩ := mem_erase.mp b
      exact (lone m (q.1 i j ux.symm)).2 ⟨v,q.1 i k vx.symm,q.1 j k ne⟩
    exact hk T ⟨fun _ i _ j ne => away (out i) (out j) (q.1 i j ne),q.2⟩
  intro C n clique maximal free
  have out {x} (i : x ∈ C) : x ∉ Q := by
    intro j
    obtain ⟨u,m,p,v,k,e,r⟩ := choice.hit C n clique maximal x i j
    exact free.2 m k (lone p (Or.inr ⟨e,Or.inl p,r⟩))
  have mem {x} (i : x ∈ C) : x ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _,out i⟩
  apply keep C n (fun _ i _ j ne => ⟨clique i j ne,mem i,mem j⟩)
    (fun z a => maximal z fun w m => (a w m).1)
  refine ⟨fun _ _ _ i j k a b c => free.1 i j k (old a) (old b) (old c),?_⟩
  intro x y i j edge
  apply free.2 i j
  refine ⟨old edge.1,?_⟩
  rintro ⟨z,a,b⟩
  by_cases m : z ∈ Q
  · exact (lone m a.symm).2 ⟨y,b.symm,old edge.1⟩
  exact edge.2 ⟨z,away (out i) m a,away (out j) m b⟩

end Erdos151
