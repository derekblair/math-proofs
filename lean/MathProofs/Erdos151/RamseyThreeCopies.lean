import MathProofs.Erdos151.RamseyMissedPair

/-! The three other doubles fill the two marks left in the
small center after removing the missed label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

theorem MissedPair.copies (p : MissedPair A L x a b) :
    ∃ P : Label, P.card = 2 ∧ P ⊆ L a ∧ Disjoint (L x) P ∧
      ∀ d ∈ twice L, d ≠ x → L d = P := by
  let P := L a \ L x
  have main : under L (L a) = (twice L).erase x := by
    have sub : under L (L a) ⊆ (twice L).erase x := by
      intro d i
      obtain ⟨m,u⟩ := mem_filter.mp i
      refine mem_erase.mpr ⟨?_,m⟩
      rintro rfl
      exact p.across (.inl (Or.inl u))
    have mem : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,p.two⟩
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem mem,p.data.four]
    exact p.data.under_center p.first p.three
  have sub (d) (m : d ∈ twice L) (ne : d ≠ x) : L d ⊆ P := by
    have i : d ∈ under L (L a) := by rw [main]; exact mem_erase.mpr ⟨ne,m⟩
    have dis := p.data.rows.apart _ _ (p.data.all_others p.two.ge p.miss m ne.symm)
    exact fun _ u => mem_sdiff.mpr ⟨(mem_filter.mp i).2 u,disjoint_left.mp dis.symm u⟩
  have upper : P.card < (L a).card := by
    apply card_lt_card
    refine ⟨sdiff_subset,?_⟩
    intro u
    exact p.across (.inl (Or.inr (fun _ j =>
      mem_other.mpr fun i => (mem_sdiff.mp (u i)).2 j)))
  have := mem_triple.mp p.first.mem
  have low := p.data.under_center p.first p.three
  rw [main] at low
  obtain ⟨d,i⟩ := card_pos.mp (show 0 < ((twice L).erase x).card by omega)
  obtain ⟨ne,m⟩ := mem_erase.mp i
  have two : (L d).card = 2 := (mem_filter.mp m).2
  have := card_le_card (sub d m ne)
  have dis : Disjoint P (L x) := sdiff_disjoint
  refine ⟨P,by omega,sdiff_subset,dis.symm,?_⟩
  intro z u v
  have size : (L z).card = 2 := (mem_filter.mp u).2
  exact eq_of_subset_of_card_le (sub z u v) (by omega)

end Erdos151.MarkSums.TripleBlocks
