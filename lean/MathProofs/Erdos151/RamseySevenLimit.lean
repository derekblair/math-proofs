import MathProofs.Erdos151.RamseyBlockContacts

/-! Seven units of excess at 126 edges allow 44 incidences, or
43 incidences with seven blanks and eighteen private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

private theorem SevenExcess.cover (p : SevenExcess A L) (h : Rows A L)
    (full : block L K ∪ block L J = triples L)
    (test : 45 ≤ (∑ x, (L x).card) ∨ 16 ≤ (once L).card) : SideCover L K J := by
  intro x
  by_cases one : (L x).card ≤ 1
  · exact .inl (side_small K one)
  by_cases three : (L x).card = 3
  · have i := mem_triple.mpr three
    rw [← full] at i
    exact (mem_union.mp i).imp side_of_block side_of_block
  have d : (L x).card = 2 := by have := p.small x; omega
  have pos : 0 < (neighborsIn A (triples L) x).card := by
    by_contra! zero
    have := p.exception h d (by omega)
    omega
  obtain ⟨y,i⟩ := card_pos.mp pos
  obtain ⟨j,e⟩ := mem_neighbors.mp i
  rw [← full] at j
  exact (mem_union.mp j).imp (side_opposite h e) (side_opposite h e)

theorem SevenExcess.ceiling (p : SevenExcess A L) (h : Rows A L) :
    (∑ x, (L x).card) ≤ 44 := by
  by_contra! many
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size] <;> decide)
  have k := mem_triple.mp i
  have upper {J : Label} (j : J.card = 3)
      (full : block L (L a) ∪ block L J = triples L) : False :=
    (not_le.mpr many) ((p.cover h full (.inl many)).bound h k j)
  by_cases sub : triples L ⊆ block L (L a)
  · exact upper k (by rw [union_idempotent]; exact Subset.antisymm (block_sub k) sub)
  obtain ⟨b,j,out⟩ := not_subset.mp sub
  exact upper (mem_triple.mp j) (two_blocks h p.size p.twelve i j out)

theorem SevenExcess.contacts (p : SevenExcess A L) (h : Rows A L)
    (high : 32 ≤ 2*(blank L).card + (once L).card)
    (few : links A (blank L) (triples L) ≤ 10) :
    (blank L).card + 3 ≤ links A (blank L) (triples L) := by
  have many : 16 ≤ (once L).card := by have := h.blanks.excludes (ramsey_four _); omega
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size] <;> decide)
  have k := mem_triple.mp i
  have left := block_five h k many high few
  have size := p.size
  obtain ⟨b,j,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (block L (L a)).card < (triples L).card by omega)
  have l := mem_triple.mp j
  have right := block_five h l many high few
  have dis := block_disjoint out
  have full := two_blocks h size p.twelve i j out
  have eq := card_union_of_disjoint dis
  rw [full,size] at eq
  have first := p.occupied h (by omega) left k (x := a) (mem_cls.mpr rfl)
  have second := p.occupied h (by omega) right l (x := b) (mem_cls.mpr rfl)
  have := partition_contacts h p.small (p.cover h full (.inr many)) first second dis full
  omega

theorem seven_limit (h : Rows A L) (m : mass A univ = 252)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 75) :
    (∑ x, (L x).card) = 44 ∨
      ((∑ x, (L x).card) = 43 ∧ (blank L).card = 7 ∧ (once L).card = 18) := by
  have p := seven_excess h m excess
  have u := p.ceiling h
  by_cases full : (∑ x, (L x).card) = 44
  · exact .inl full
  have high : 32 ≤ 2*(blank L).card + (once L).card := by omega
  have size := card_le_card (show triples L ⊆ univ \ (blank L ∪ once L) from by
    intro x i
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have three := mem_triple.mp i
    simp [blank,mem_once,three])
  have sep : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_union_of_disjoint sep,p.size] at size
  obtain ⟨few,eq⟩ := tight_side_budget h (T := triples L)
    (fun _ i => by rw [mem_triple.mp i] <;> decide) (by omega) high
  have := eq (p.contacts h high few)
  omega

end Erdos151.MarkSums.TripleBlocks
