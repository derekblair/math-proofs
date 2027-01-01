import MathProofs.Erdos151.RamseySharedCut
import MathProofs.Erdos151.RamseyLowPairs
import MathProofs.Erdos151.RamseyForkMarks
import MathProofs.Erdos151.RamseyForkEnds

/-! For the double on the center side of the fork, four vertices
belong to both rows. Four triples and the other double avoid both.
A tight degree sum forbids a union of size at most ten. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenRoom
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point} {d f : Point}

open TripleBlocks

theorem shared (p : Fork A L x) (lab : L d = {a,b}) (first : (L d).card = 2)
    (inc : L d ⊆ L x) : 4 ≤ (row L a ∩ row L b).card := by
  obtain ⟨_,C,_,sub,_,two,_,both⟩ := p.ends (d := d) (double_spare p.split.rows first)
  have out : x ∉ C := fun i => (mem_sdiff.mp (sub i)).2
    (mem_union_left _ (mem_cls.mpr rfl))
  have diff : d ∉ insert x C := by
    intro i
    have t : d ∈ triples L := by
      rcases mem_insert.mp i with e|j
      · rw [e]; exact p.center
      exact (mem_sdiff.mp (sub j)).1
    have := mem_triple.mp t
    omega
  have all (y) (i : y ∈ insert d (insert x C)) : L d ⊆ L y := by
    rcases mem_insert.mp i with rfl|j
    · exact Subset.rfl
    rcases mem_insert.mp j with e|k
    · rwa [e]
    exact both y k
  have bound : insert d (insert x C) ⊆ row L a ∩ row L b := by
    intro y i
    have contain := all y i
    rw [lab] at contain
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,contain (mem_insert_self _ _)⟩,
      mem_filter.mpr ⟨mem_univ _,contain (by simp)⟩⟩
  have := card_le_card bound
  rw [card_insert_of_notMem diff,card_insert_of_notMem out,two] at this
  exact this

theorem union_size (h : Rows A L) (seven : (blank L).card = 7) (eighteen : (once L).card = 18)
    (lab : L d = {a,b}) (second : (L f).card = 2) (sep : Disjoint (L d) (L f))
    (hits : 4 ≤ (neighborsIn A (triples L) d).card)
    (few : (group L a).card + (group L b).card ≤ 6) :
    (row L a ∪ row L b).card ≤ 10 := by
  let D := insert f (neighborsIn A (triples L) d)
  let S := blank L ∪ once L
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  have size : S.card = 25 := by unfold S; rw [card_union_of_disjoint dis,seven,eighteen]
  have out : f ∉ neighborsIn A (triples L) d := by
    intro j
    have := mem_triple.mp (mem_neighbors.mp j).1
    omega
  have many : 5 ≤ D.card := by unfold D; rw [card_insert_of_notMem out]; omega
  have big (y) (i : y ∈ D) : 2 ≤ (L y).card := by
    rcases mem_insert.mp i with e|j
    · rw [e,second]
    rw [mem_triple.mp (mem_neighbors.mp j).1]
    decide
  have apart : Disjoint S D := by
    apply disjoint_left.mpr
    intro y i j
    have := big y j
    rcases mem_union.mp i with k|k
    · have := (mem_filter.mp k).2
      omega
    have := mem_once.mp k
    omega
  have left : (univ \ (S ∪ D)).card ≤ 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint apart,size]
    omega
  have sub : row L a ∪ row L b ⊆ group L a ∪ group L b ∪ (univ \ (S ∪ D)) := by
    intro y i
    have j : ∃ r ∈ L d, r ∈ L y := by
      rw [lab]
      rcases mem_union.mp i with k|k
      · exact ⟨a,mem_insert_self _ _,(mem_filter.mp k).2⟩
      exact ⟨b,by simp,(mem_filter.mp k).2⟩
    obtain ⟨r,m,n⟩ := j
    by_cases k : y ∈ S
    · apply mem_union_left
      have pos := card_pos.mpr (show (L y).Nonempty from ⟨r,n⟩)
      have one := mem_once.mp ((mem_union.mp k).resolve_left (fun q => by
        have := (mem_filter.mp q).2
        omega))
      have eq : L y = {r} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr n)
        (by rw [one,card_singleton])).symm
      rw [lab,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
    apply mem_union_right
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro u
    rcases mem_insert.mp ((mem_union.mp u).resolve_left k) with e|q
    · rw [e] at n
      exact disjoint_left.mp sep m n
    exact disjoint_left.mp (h.apart _ _ (mem_neighbors.mp q).2) m n
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (group L a) (group L b)
  omega

set_option synthInstance.maxSize 2048 in
theorem ten_impossible {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 256) (seven : (blank L).card = 7) (s : (∑ z, (L z).card) = 43)
    (ne : a ≠ b) (small : (row L a ∪ row L b).card ≤ 10)
    (many : 4 ≤ (row L a ∩ row L b).card) : False := by
  have h := of_layer g ok
  have n : (univ \ ({a,b} : Label)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have cut := rebuild_thin_inside ok g (univ \ {a,b})
  rw [n] at cut
  have hi := cut.excludes ((active_inputs (V := World)).eight29 _)
  have eq : (lifted L (univ \ {a,b})).card + (row L a ∪ row L b).card = 38 := by
    rw [lifted,card_union_of_disjoint lifted_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ mark_injective,n,row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    omega
  have floor := (active_inputs (V := World)).at28 cut (by omega)
  rw [rebuild_mass_inside,row_complement] at floor
  have cost := exact_row_cost h (by omega) a b
  dsimp only at cost
  rw [exclusive_mass h] at cost
  have sub : row L a ∩ row L b ⊆ row L a ∪ row L b :=
    fun _ i => mem_union_left _ (mem_inter.mp i).1
  have few : ((row L a ∪ row L b) \ (row L a ∩ row L b)).card ≤ 6 := by
    rw [card_sdiff_of_subset sub]
    omega
  have := (LowPairs.mass_bound h.thin.tf _).trans (Nat.pow_le_pow_left few 2)
  omega

end Erdos151.MarkSums.SevenRoom
