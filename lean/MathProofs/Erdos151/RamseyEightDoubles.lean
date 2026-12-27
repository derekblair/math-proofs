import MathProofs.Erdos151.RamseyEightMissing
import MathProofs.Erdos151.RamseyTripleBlocks

/-! Adjoin all doubles to an independent triple on four blanks
and one small group. This permits at most two doubles, whereas
the incidence and deletion bounds require at least three. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Finset Point}

theorem LowSet.double_limit (u : LowSet A L X) : (twice L).card ≤ 2 := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (smallMarks L).card by have := u.small_size; omega)
  have two : (group L a).card = 2 := (mem_filter.mp m).2
  have mark (z) (i : z ∈ twice L) : a ∈ L z := by rw [u.double_label i]; exact m
  have free := (u.rows.row_ind a).subset (show twice L ⊆ row L a from
    fun z i => mem_filter.mpr ⟨mem_univ _,mark z i⟩)
  let S := (blank L \ X) ∪ group L a
  have size : S.card = 6 := by
    unfold S
    rw [card_union_of_disjoint ((blank_disjoint L a).mono_left sdiff_subset),
      card_sdiff_of_subset u.sub,u.eight,u.places.1,two]
  obtain ⟨I,sub,three,ind⟩ := triple_of_six (u.rows.thin.restrict (subset_univ S)).tf size.ge
  have both : Independent A (twice L ∪ I) := by
    apply free.combine ind
    intro z i y j e
    rcases mem_union.mp (sub j) with k|k
    · have := (u.touch_high k i e (mark z i)).2
      omega
    exact disjoint_left.mp (u.rows.apart _ _ e) (mark z i)
      (by rw [(mem_filter.mp k).2]; exact mem_singleton_self _)
  have dis : Disjoint (twice L) I := by
    apply disjoint_left.mpr
    intro y i j
    have d : (L y).card = 2 := (mem_filter.mp i).2
    rcases mem_union.mp (sub j) with k|k
    · have z : (L y).card = 0 := (mem_filter.mp (mem_sdiff.mp k).1).2
      omega
    rw [(mem_filter.mp k).2,card_singleton] at d
    omega
  have inside : (twice L ∪ I).biUnion L ⊆ smallMarks L := by
    intro b v
    obtain ⟨y,i,j⟩ := mem_biUnion.mp v
    rcases mem_union.mp i with r|r
    · rwa [u.double_label r] at j
    rcases mem_union.mp (sub r) with k|k
    · have z : (L y).card = 0 := (mem_filter.mp (mem_sdiff.mp k).1).2
      have := card_pos.mpr (show (L y).Nonempty from ⟨b,j⟩)
      omega
    rw [(mem_filter.mp k).2,mem_singleton] at j
    exact j.symm ▸ m
  have cap := u.rows.marks _ both
  rw [card_union_of_disjoint dis,three] at cap
  have := card_le_card inside
  have := u.small_size
  omega

theorem eight_fifteen (h : Rows A L) (c : CoversBlanks A L)
    (lower : 252 ≤ mass A univ) (eight : (blank L).card = 8) : (once L).card ≤ 15 := by
  by_contra! big
  have p : (once L).card = 16 := by have := h.eight_private c eight; omega
  obtain ⟨X,u⟩ := low_set h c eight p
  have := u.double_limit
  have := double_count L
  have := h.budget
  obtain ⟨_,even⟩ := mass_even A univ
  by_cases m : mass A univ = 252
  · have := rounded126 h m
    exact not_extreme h (.inl ⟨m,by omega⟩)
  by_cases m127 : mass A univ = 254
  · exact no_eight127 h m127 (by omega) (by omega)
  omega

end Erdos151.MarkSums.EightBlanks
