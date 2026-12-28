import MathProofs.Erdos151.RamseyOppositeDouble

/-! Separate the two tree shapes. In a three plus two split
a possible repeat and the fourth single cannot coexist. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full HighSix.Tight

theorem tree_counts (p : Five A L) (g : Grid L K J) (sep : Disjoint (block L K) (block L J)) :
    ((twice L).card ≤ 4 + (fit L K ∩ fit L J).card) ∨
    ((∑ z, (L z).card) ≤ 43 ∧ (twice L).card ≤ 6 + (fit L K ∩ fit L J).card ∧
      ((sixes A).card = 5 → (∑ z, (L z).card) ≤ 41)) := by
  have n := card_union_of_disjoint sep
  rw [g.cover,p.size] at n
  have a := p.extra_cost g.k
  have b := p.extra_cost g.j
  have c := p.single_limit
  have d := p.account_doubles g
  by_cases four : (block L K).card = 4 ∨ (block L J).card = 4
  · have few : (twice L).card ≤ 6 + (fit L K ∩ fit L J).card := by omega
    rcases four with l|r
    · have m := p.four_block g.k l
      exact .inr ⟨m.1,few,m.2⟩
    have m := p.four_block g.j r
    exact .inr ⟨m.1,few,m.2⟩
  left
  have := p.proper g.k
  have := p.proper g.j
  have left := a.2 (by omega)
  have right := b.2 (by omega)
  rcases p.six_mass with h|h <;> omega

theorem high_blanks (p : Five A L) (short : ShortPairs L) :
    (twice L).card ≤ 5 ∨ ((∑ z, (L z).card) ≤ 43 ∧ (twice L).card ≤ 7) := by
  obtain ⟨U,V,g,sep⟩ := p.grid
  have := p.overlap g short
  rcases p.tree_counts g sep with h|h <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
