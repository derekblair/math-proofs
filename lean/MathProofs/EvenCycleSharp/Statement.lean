import MathProofs.StrongCliqueMatching.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! A strong clique is a set of edges of the host in which any two members share
an endpoint or are joined by an edge of the host. The host may contain edges
outside the set, and the forbidden cycle of length `2k` may have chords. -/
namespace EvenCycleSharp
open SimpleGraph
variable {V : Type*}

/-- Every pair of selected edges shares an endpoint or has an ambient cross edge. -/
def Strong (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  ∀ ⦃a b c d : V⦄, s(a,b) ∈ F → s(c,d) ∈ F →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- The endpoint condition agrees with distance at most two in the line graph. -/
theorem strong_iff {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (sub : ∀ e ∈ F, e ∈ G.edgeSet) :
    Strong G F ↔ ∀ e ∈ F, ∀ f ∈ F, ∀ (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet),
      G.lineGraph.edist ⟨e,he⟩ ⟨f,hf⟩ ≤ 2 := by
  constructor
  · intro h e he f hf u v
    apply (CCKP43.strongAdj_iff_lineGraph_edist_le_two G ⟨e,u⟩ ⟨f,v⟩).mp
    change CCKP43.StrongAdj G e f
    induction e using Sym2.ind with | _ a b =>
    induction f using Sym2.ind with | _ c d =>
    have edge := h he hf
    simp only [CCKP43.StrongAdj,Sym2.mem_iff]
    grind
  · intro h a b c d he hf
    have edge := (CCKP43.strongAdj_iff_lineGraph_edist_le_two G
      ⟨_,sub _ he⟩ ⟨_,sub _ hf⟩).mpr (h _ he _ hf _ _)
    obtain ⟨x,y,hx,hy,k⟩ := edge
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;>
      rcases Sym2.mem_iff.mp hy with rfl|rfl <;> tauto

/-- Sizes of strong cliques in finite hosts in which every degree is at most `Δ`
and no cycle has length `2k`. -/
def sizes (k Δ : ℕ) : Set ℕ := {m |
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj)
    (F : Finset (Sym2 W)),
    (∀ v, G.degree v ≤ Δ) ∧
    (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2 * k) ∧
    F ⊆ G.edgeFinset ∧ Strong G F ∧ F.card = m}

end EvenCycleSharp
