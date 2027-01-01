import MathProofs.Erdos151.RamseyFive129Limits

/-! If at most one positive vertex misses a mark, all edges between
triples meet that vertex. An isolated triple puts both spare units
outside the triples, so no vertex of degree five can discount the gain. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem star (h : Rows A L) (w : Fin 6)
    (few : ((supportOf fun z => extra (L z).card).filter fun z => w ∉ L z).card ≤ 1)
    {n : ℕ} (deg : ∀ z ∈ triples L, (neighborsIn A (triples L) z).card ≤ n) :
    mass A (triples L) ≤ 2*n := by
  let B := (triples L).filter fun z => w ∉ L z
  have sub : B ⊆ triples L := filter_subset _ _
  have size : B.card ≤ 1 :=
    (card_le_card (filter_subset_filter (fun z => w ∉ L z) (triple_support L))).trans few
  have inside : triples L \ B ⊆ row L w := by
    intro z i
    obtain ⟨j,out⟩ := mem_sdiff.mp i
    exact mem_filter.mpr ⟨mem_univ _,by
      by_contra no
      exact out (mem_filter.mpr ⟨j,no⟩)⟩
  have zero : mass A (triples L \ B) = 0 := links_independent ((h.row_ind w).subset inside)
  have cap : links A B (triples L) ≤ n := by
    have pay := sum_le_sum (s := B) fun z i => deg z (sub i)
    rw [sum_const,smul_eq_mul] at pay
    exact pay.trans ((Nat.mul_le_mul_right n size).trans (one_mul n).le)
  have dis : Disjoint (triples L \ B) B := sdiff_disjoint
  have total := links_join (G := A) dis
  have part := links_split (G := A) (U := B) dis
  rw [sdiff_union_of_subset sub,zero] at total
  rw [sdiff_union_of_subset sub,links_self,links_flip A B (triples L \ B)] at part
  omega

private theorem isolated_gain (h : Rows A L) (m : 258 ≤ mass A univ)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 41)
    (size : (triples L).card = 6) (cap : mass A (triples L) ≤ 4) :
    18 ≤ gains A L := by
  obtain ⟨y,i,zero⟩ : ∃ y ∈ triples L, (neighborsIn A (triples L) y).card = 0 := by
    by_contra! no
    have pay := sum_le_sum (s := triples L) fun z j => Nat.one_le_iff_ne_zero.mpr (no z j)
    rw [sum_const,smul_eq_mul,size] at pay
    change 6*1 ≤ mass A (triples L) at pay
    omega
  have line := spare_line h y
  rw [mem_triple.mp i,zero] at line
  have total := spare_total h
  have cost := sum_le_sum_of_subset (f := spare A L) (subset_univ (neighborsIn A univ y))
  have eq : mass A univ = 258 := by omega
  have none : (univ.filter fun z => (neighborsIn A univ z).card = 5).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x j
    have five := (mem_filter.mp j).2
    have tri := (Five129.five_center h eq t p s x five).1.mem
    have out : x ∉ neighborsIn A univ y := by
      intro u
      have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
        ⟨x,mem_neighbors.mpr ⟨tri,(mem_neighbors.mp u).2⟩⟩)
      omega
    have pay := sum_le_sum_of_subset (f := spare A L)
      (subset_univ (insert x (neighborsIn A univ y)))
    rw [sum_insert out,spare,five,if_pos tri] at pay
    omega
  obtain ⟨_,bound⟩ := Low127.gain_bounds h
  rw [LowPairs.extra_support,t,p,s,eq,none] at bound
  omega

theorem exclude41 (h : Rows A L) (m : 258 ≤ mass A univ)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 41)
    (w : Fin 6)
    (few : ((supportOf fun z => extra (L z).card).filter fun z => w ∉ L z).card ≤ 1)
    (need : 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card) + 24) :
    False := by
  have small := Five129.high_small h p.ge (by omega)
  have size : (triples L).card = 6 := by have := count_triples small; omega
  have sub := triple_support L
  have eq := (eq_of_subset_of_card_le sub (by rw [LowPairs.extra_support,t,p,size]; decide)).symm
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub
    (triple_shape small)
  rw [Heavy.restrict_total,eq,links_self,Finset.sdiff_self] at split
  have empty : mass A ∅ = 0 := by simp [mass]
  rw [empty,add_zero] at split
  have deg (x) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card ≤ 2 := by
    by_contra! big
    obtain ⟨y,j⟩ := card_pos.mp (show 0 < (neighborsIn A (triples L) x).card by omega)
    have := card_pos.mpr (show (neighborsIn A (triples L) y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2.symm⟩⟩)
    have := few_contacts h (.inl ⟨t,p⟩)
    have := edge_degrees h (by omega) (by omega) i (mem_neighbors.mp j).1 (mem_neighbors.mp j).2
    omega
  have cap := star h w few deg
  have gain := isolated_gain h m t p s size cap
  have := star h w few (light_degree h (by omega) (by omega) (by omega))
  omega

end Erdos151.MarkSums.FullSide
