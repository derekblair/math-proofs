import MathProofs.Erdos151.RamseyFullSide41

/-! At forty incidences the five triples form a matching. If all but
one positive label contain the same mark, the exceptional vertex must
pay for its blank contact even when it is the double. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem price40 : ∀ i ≤ 3, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    2*d + 6*(if i = 3 then 1 else 0) + 2*(if i = 2 then 1 else 0) ≤
      gain i d + 16 := by decide +kernel

private theorem gain40 (h : Rows A L) (m : mass A univ = 260)
    (small : ∀ z, (L z).card ≤ 3) (five : (triples L).card = 5)
    (one : (twice L).card = 1) : 8 ≤ gains A L := by
  have each (z) (i : z ∈ univ) := price40 _ (small z) _
    (h.thin.deg i) (min_five h.thin z) (h.degree z)
  have pay := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at pay
  change 2*mass A univ + 6*(triples L).card + 2*(twice L).card ≤ gains A L + 34*16 at pay
  omega

theorem exclude40 (h : Rows A L) (m : mass A univ = 260)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (w : Fin 6) (few : ((supportOf fun z => extra (L z).card).filter fun z => w ∉ L z).card ≤ 1)
    (hit : ∀ z, 2 ≤ (L z).card → w ∉ L z → (neighborsIn A (blank L) z).Nonempty)
    (need : 4 + 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card)) :
    False := by
  have small := Five129.high_small h p.ge (by omega)
  have five : (triples L).card = 5 := by have := count_triples small; omega
  have := exact_doubles h
  have := SixBlanks.count_large h
  have one : (twice L).card = 1 := by omega
  have := gain40 h m small five one
  have deg := Five129.matching h t p (card_pos.mp (by omega))
  obtain ⟨d,single⟩ := card_eq_one.mp one
  have two : (L d).card = 2 := (mem_filter.mp (single.symm.subset (mem_singleton_self d))).2
  let U := supportOf fun z => extra (L z).card
  have eq : U \ triples L = {d} := by
    rw [← single]
    ext z
    have := small z
    simp only [U,supportOf,extra,mem_sdiff,mem_filter,mem_univ,true_and,mem_triple,twice]
    omega
  have sub := triple_support L
  have part := links_split (G := A) (U := triples L)
    (show Disjoint (U \ triples L) (triples L) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self,eq,links_flip A (triples L) {d}] at part
  have contact : links A {d} (triples L) = (neighborsIn A (triples L) d).card :=
    by rw [links,sum_singleton]
  rw [contact] at part
  have zero : mass A {d} = 0 := links_independent (ActiveCuts.one_independent A d)
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub
    (triple_shape small)
  rw [Heavy.restrict_total,part,eq,zero] at split
  let B := (triples L).filter fun z => w ∉ L z
  have inc : B ⊆ triples L := filter_subset _ _
  have short : B.card ≤ 1 :=
    (card_le_card (filter_subset_filter (fun z => w ∉ L z) sub)).trans few
  by_cases wd : w ∈ L d
  · have near : neighborsIn A (triples L) d ⊆ B := by
      intro z i
      obtain ⟨j,e⟩ := mem_neighbors.mp i
      exact mem_filter.mpr ⟨j,disjoint_left.mp (h.apart _ _ e) wd⟩
    have := card_le_card near
    have := star h w few deg
    omega
  have ind : Independent A (triples L) := by
    apply (h.row_ind w).subset
    intro z i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra n
    have j : d ∈ U := mem_filter.mpr ⟨mem_univ _,by simp [two,extra]⟩
    have same : z = d := card_le_one_iff.mp few (mem_filter.mpr ⟨sub i,n⟩)
      (mem_filter.mpr ⟨j,wd⟩)
    rw [← same,mem_triple.mp i] at two
    omega
  have none : mass A (triples L) = 0 := links_independent ind
  have load := single_le_sum (f := fun z => (neighborsIn A (blank L) z).card * extra (L z).card)
    (fun _ _ => Nat.zero_le _) (mem_univ d)
  rw [two,show extra 2 = 1 by rfl,mul_one] at load
  change (neighborsIn A (blank L) d).card ≤ blankLoad A L at load
  have := card_pos.mpr (hit d two.ge wd)
  have := card_le_card (show neighborsIn A (triples L) d ⊆ triples L from filter_subset _ _)
  omega

end Erdos151.MarkSums.FullSide
