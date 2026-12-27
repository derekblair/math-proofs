import MathProofs.Erdos151.RamseyThreeCopies

/-! The pair lies in one side of the small block. In the other
partition the two cells on that side have total size three. If
one row has length eight, its mark occupies a cell alone. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

variable {r s : Fin 6}

theorem MissedPair.cell (p : MissedPair A L x a b) (u : r ∈ L a) (out : r ∉ L x)
    {J : Label} (side : J = L b ∨ J = other (L b)) (v : r ∈ J) :
    (row L r).card + (L a ∩ J).card ≤ 9 := by
  have k := mem_triple.mp p.second.mem
  have j : J.card = 3 := by
    rcases side with e|e
    · rw [e,k]
    rw [e,other_three k]
  have cover (z) (i : z ∈ univ \ {x}) : OnSide (L z) (L a) ∨ OnSide (L z) J := by
    have h := p.cover z (fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e))
    rcases side with e|e
    · rwa [e]
    rw [e]
    exact h.imp_right OnSide.flip
  have sub : row L r ⊆ (univ \ {x}).filter fun z => r ∈ L z := by
    intro z i
    have m : r ∈ L z := (mem_filter.mp i).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,m⟩
    intro e
    rw [mem_singleton.mp e] at m
    exact out m
  have := cell_row_on p.data.rows (mem_triple.mp p.first.mem) j cover r (mem_inter.mpr ⟨u,v⟩)
  have := card_le_card sub
  omega

theorem MissedPair.long_row (p : MissedPair A L x a b) (ne : r ≠ s)
    (sub : ({r,s} : Label) ⊆ L a) (dis : Disjoint (L x) ({r,s} : Label))
    (long : 8 ≤ (row L r).card) :
    (row L s).card ≤ 7 ∧ ¬ OnSide {r,s} (L b) := by
  have i : r ∈ ({r,s} : Label) := mem_insert_self _ _
  have j : s ∈ ({r,s} : Label) := mem_insert_of_mem (mem_singleton_self _)
  have choose : ∃ J, (J = L b ∨ J = other (L b)) ∧ r ∈ J := by
    by_cases m : r ∈ L b
    · exact ⟨L b,.inl rfl,m⟩
    exact ⟨other (L b),.inr rfl,mem_other.mpr m⟩
  obtain ⟨J,side,inJ⟩ := choose
  have left := p.cell (sub i) (disjoint_left.mp dis.symm i) side inJ
  have out : s ∉ J := by
    intro m
    have : 1 < (L a ∩ J).card := one_lt_card.mpr
      ⟨r,mem_inter.mpr ⟨sub i,inJ⟩,s,mem_inter.mpr ⟨sub j,m⟩,ne⟩
    omega
  have flip : other J = L b ∨ other J = other (L b) := by
    rcases side with e|e
    · exact .inr (congrArg other e)
    exact .inl (by rw [e,other_other])
  have right := p.cell (sub j) (disjoint_left.mp dis.symm j) flip (mem_other.mpr out)
  have split : L a \ (L a ∩ J) = L a ∩ other J := by
    ext z
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  have size := card_sdiff_add_card_eq_card (show L a ∩ J ⊆ L a from inter_subset_left)
  rw [split,mem_triple.mp p.first.mem] at size
  refine ⟨by omega,?_⟩
  intro both
  have alt : OnSide {r,s} J := by
    rcases side with e|e
    · rwa [e]
    rw [e]
    exact both.flip
  exact Or.elim alt (fun h => out (h j)) (fun h => mem_other.mp (h i) inJ)

theorem MissedPair.shared (p : MissedPair A L x a b) (sub : ({r,s} : Label) ⊆ L a)
    (same : ∀ d ∈ twice L, d ≠ x → L d = {r,s}) :
    4 ≤ (row L r ∩ row L s).card := by
  have mem : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,p.two⟩
  have absent : a ∉ (twice L).erase x := by
    intro i
    have two : (L a).card = 2 := (mem_filter.mp (mem_erase.mp i).2).2
    have := mem_triple.mp p.first.mem
    omega
  have inc : insert a ((twice L).erase x) ⊆ row L r ∩ row L s := by
    intro z i
    have both : ({r,s} : Label) ⊆ L z := by
      rcases mem_insert.mp i with rfl|j
      · exact sub
      exact (same z (mem_erase.mp j).2 (mem_erase.mp j).1).symm.subset
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,both (mem_insert_self _ _)⟩,
      mem_filter.mpr ⟨mem_univ _,both (mem_insert_of_mem (mem_singleton_self _))⟩⟩
  have h := card_le_card inc
  rw [card_insert_of_notMem absent,card_erase_of_mem mem,p.data.four] at h
  exact h

end Erdos151.MarkSums.TripleBlocks
