import MathProofs.HasseJump.ExpressionProbe

/-! # Balancing terminals using one edge of a hidden presentation -/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

variable {V : Type} [DecidableEq V] [Fintype V]
  {G : V → V → Prop} [DecidableRel G] {k b : ℕ} {S : Finset V}

def Balanced (T A : Finset V) :=
  3 * (T ∩ A).card ≤ 2 * T.card ∧ 3 * (T ∩ (univ \ A)).card ≤ 2 * T.card

theorem partition (T A : Finset V) :
    (T ∩ A).card + (T ∩ (univ \ A)).card = T.card := by
  have sep : Disjoint (T ∩ A) (T ∩ (univ \ A)) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp (mem_inter.mp m).2).2 (mem_inter.mp h).2
  have cover : (T ∩ A) ∪ (T ∩ (univ \ A)) = T := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    tauto
  rw [← card_union_of_disjoint sep,cover]

private theorem descend (p : Plan G k b S) (T : Finset V) (many : 2 ≤ T.card)
    (big : T.card ≤ 3 * (T ∩ S).card) :
    ∃ A, Balanced T A ∧ load G A ≤ k := by
  induction p with
  | @base S small fits =>
    have le : (T ∩ S).card ≤ S.card := card_le_card inter_subset_right
    exact ⟨S,⟨by omega,by have := partition T S; omega⟩,fits⟩
  | @split A B _ _ _ _ sep fits _ il ir =>
    by_cases enough : 3 * (T ∩ (A ∪ B)).card ≤ 2 * T.card
    · exact ⟨_,⟨enough,by have := partition T (A ∪ B); omega⟩,fits⟩
    have dis : Disjoint (T ∩ A) (T ∩ B) :=
      disjoint_left.mpr fun _ a b => disjoint_left.mp sep (mem_inter.mp a).2 (mem_inter.mp b).2
    rw [inter_union_distrib_left,card_union_of_disjoint dis] at enough
    by_cases left : T.card ≤ 3 * (T ∩ A).card
    · exact il left
    · exact ir (by omega)

theorem balance (p : Plan G k b univ) (T : Finset V) (many : 2 ≤ T.card) :
    ∃ A, Balanced T A ∧ load G A ≤ k :=
  descend p T many (by rw [inter_univ]; omega)

end HasseJump.Clique.Search.Probe
