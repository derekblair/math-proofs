import MathProofs.Erdos151.RamseySixFree
import MathProofs.Erdos151.RamseyMatchingCopies

/-! The two complementary classes of a fork would keep at most
30 vertices between them, counting multiplicity. They keep every
private vertex, each blank at least once and four blanks twice. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x : Point}

private theorem two_copies (h : Rows A L) (k : K.card = 3) (n : 2 ≤ (cls L K).card) :
    (kept A L K).card ≤ 13 := by
  have cap := adjoin_class (U := kept A L K) (n := 4) h k (by omega)
    (fun _ i => (mem_filter.mp i).2)
  have := (edge_bounds 4 (by decide) cap).1
  change (kept A L K).card < 14 at this
  omega

private theorem kept_blank (m : x ∈ blank L) (miss : ∀ y ∈ cls L K, ¬ A.Adj x y) :
    x ∈ kept A L K := by
  have zero : (L x).card = 0 := (mem_filter.mp m).2
  exact mem_filter.mpr ⟨mem_univ _,by omega,by rw [card_eq_zero.mp zero]; exact empty_subset _,miss⟩

theorem triple_limit (p : SixBudget A L) (x : Point) (m : x ∈ triples L) :
    (neighborsIn A (triples L) x).card ≤ 1 := by
  by_contra! many
  let K := L x
  let J := other K
  let S := kept A L K
  let T := kept A L J
  let D := blank L \ freeBlanks A L
  have k : K.card = 3 := mem_triple.mp m
  have j : J.card = 3 := other_three k
  have i : x ∈ cls L K := mem_cls.mpr rfl
  have left : 1 ≤ (cls L K).card := card_pos.mpr ⟨x,i⟩
  have sub := opposite_class p.toRows k i
  have right : 2 ≤ (cls L J).card := le_trans many (card_le_card sub)
  have cap : T.card ≤ 13 := two_copies p.toRows j right
  have total : (S ∪ T).card + (S ∩ T).card = S.card + T.card := card_union_add_card_inter _ _
  have four : 4 ≤ D.card := by
    have inc : freeBlanks A L ⊆ blank L := filter_subset _ _
    unfold D
    rw [card_sdiff_of_subset inc,p.six]
    have := free_limit p
    omega
  have dup : D ⊆ S ∩ T := by
    intro z u
    obtain ⟨b,no⟩ := mem_sdiff.mp u
    have keep (H : Label) (c : H.card = 3) : z ∈ kept A L H := by
      apply kept_blank b
      intro y v e
      exact no (positive_free p b (y := y) (by rw [mem_cls.mp v,c]; decide) e)
    exact mem_inter.mpr ⟨keep K k,keep J j⟩
  have both := card_le_card dup
  have singles : once L ⊆ S ∪ T := by
    intro z u
    have one := mem_once.mp u
    have keep (H : Label) (sub : L z ⊆ H) : z ∈ kept A L H :=
      kept_nonblank p.toRows (by omega) (by omega) sub
    exact mem_union.mpr ((side_small K one.le).imp (keep K) (keep J))
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  have unique : cls L K = {x} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr i)
    rw [card_singleton]
    by_contra! second
    have a : S.card ≤ 13 := two_copies p.toRows k second
    have one : D ⊆ S ∪ T := fun _ u => mem_union_left _ (mem_inter.mp (dup u)).1
    have lower := card_le_card (union_subset one singles)
    rw [card_union_of_disjoint (dis.mono_left sdiff_subset),p.count] at lower
    omega
  have full : neighborsIn A (triples L) x = cls L J :=
    eq_of_subset_of_card_le sub ((private_copies p.toRows p.count.ge j).trans many)
  have cover : blank L ⊆ S ∪ T := by
    intro z u
    by_cases adj : A.Adj z x
    · refine mem_union_right _ (kept_blank (K := J) u ?_)
      intro y v e
      rw [← full] at v
      exact p.thin.tf (mem_univ z) (mem_univ x) (mem_univ y) adj e (mem_neighbors.mp v).2
    refine mem_union_left _ (kept_blank (K := K) u ?_)
    intro y v
    rw [unique,mem_singleton] at v
    rwa [v]
  have lower := card_le_card (union_subset cover singles)
  rw [card_union_of_disjoint dis,p.six,p.count] at lower
  have five := adjoin_class (U := S) (n := 5) p.toRows k (by omega)
    (fun _ u => (mem_filter.mp u).2)
  have order := (edge_bounds 5 (by decide) five).1
  change S.card < 18 at order
  omega

end Erdos151.MarkSums.SixBlanks
