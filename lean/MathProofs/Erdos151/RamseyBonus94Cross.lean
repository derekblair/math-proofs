import MathProofs.Erdos151.RamseyBonus94Repeat

/-! At 39 incidences the lengths are 666777 or 666678. Every
seven sees at least four marks including itself. Count pairs of a
seven with a six on which they have a common entry. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Bonus94
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

def fromSeven (L : Point → Label) (a : Fin 6) :=
  ((row L a).biUnion L \ longerRows L).image fun b => ({a,b} : Label)

def meetings (L : Point → Label) :=
  (longerRows L \ tall L).biUnion (fromSeven L)

def singleMeetings (L : Point → Label) :=
  (meetings L).filter fun K => ¬ Repeated L K

private theorem cross_rows (i : K ∈ meetings L) :
    ∃ a ∈ longerRows L \ tall L, ∃ b ∈ (row L a).biUnion L \ longerRows L,
      K = {a,b} ∧ a ≠ b := by
  obtain ⟨a,j,m⟩ := mem_biUnion.mp i
  obtain ⟨b,k,rfl⟩ := mem_image.mp m
  exact ⟨a,j,b,k,rfl,fun e => (mem_sdiff.mp k).2 (e ▸ (mem_sdiff.mp j).1)⟩

theorem meetings_sub (L : Point → Label) : meetings L ⊆ pairs := by
  intro K i
  obtain ⟨a,_,b,_,rfl,ne⟩ := cross_rows i
  exact mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩

theorem single_order (long : ∀ a, 6 ≤ (row L a).card) (i : K ∈ singleMeetings L) :
    hasSixRow L K ∧ restoredOrder L K = 26 := by
  obtain ⟨j,unique⟩ := mem_filter.mp i
  obtain ⟨a,u,b,v,rfl,ne⟩ := cross_rows j
  have six : (row L b).card = 6 := by
    have := long b
    by_contra bad
    exact (mem_sdiff.mp v).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have seven : (row L a).card = 7 := by
    have high : 7 ≤ (row L a).card := (mem_filter.mp (mem_sdiff.mp u).1).2
    by_contra bad
    exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have inc (x) (m : x ∈ row L a ∩ row L b) : ({a,b} : Label) ⊆ L x :=
    insert_subset (mem_filter.mp (mem_inter.mp m).1).2
      (singleton_subset_iff.mpr (mem_filter.mp (mem_inter.mp m).2).2)
  have small : (row L a ∩ row L b).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y l r
    by_contra diff
    exact unique ⟨x,y,diff,inc x l,inc y r⟩
  obtain ⟨x,m,hit⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
  have pos := card_pos.mpr (show (row L a ∩ row L b).Nonempty from
    ⟨x,mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,hit⟩⟩⟩)
  refine ⟨⟨a,b,ne,rfl,six⟩,?_⟩
  rw [restoredOrder,TripleBlocks.row_complement,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]
  have := card_union_add_card_inter (row L a) (row L b)
  omega

private theorem count_meetings (h : Rows A L) :
    (longerRows L \ tall L).card * (4 - (longerRows L).card) ≤ (meetings L).card := by
  have sep : (↑(longerRows L \ tall L) : Set (Fin 6)).PairwiseDisjoint (fromSeven L) := by
    intro a i b _ ne
    apply disjoint_left.mpr
    intro K u v
    obtain ⟨c,_,rfl⟩ := mem_image.mp u
    obtain ⟨d,j,eq⟩ := mem_image.mp v
    have m : a ∈ ({b,d} : Label) := eq.symm.subset (mem_insert_self _ _)
    have ad := mem_singleton.mp ((mem_insert.mp m).resolve_left ne)
    exact (mem_sdiff.mp j).2 (ad ▸ (mem_sdiff.mp i).1)
  have each (a) (i : a ∈ longerRows L \ tall L) :
      4 - (longerRows L).card ≤ (fromSeven L a).card := by
    have inj : Set.InjOn (fun b => ({a,b} : Label))
        ↑((row L a).biUnion L \ longerRows L) := by
      intro b j c _ eq
      have ne : b ≠ a := by
        intro same
        exact (mem_sdiff.mp j).2 (same.symm ▸ (mem_sdiff.mp i).1)
      have m : b ∈ ({a,c} : Label) := eq.subset (by simp)
      exact mem_singleton.mp ((mem_insert.mp m).resolve_left ne)
    rw [fromSeven,card_image_of_injOn inj]
    have high : 7 ≤ (row L a).card := (mem_filter.mp (mem_sdiff.mp i).1).2
    have := h.marks _ (h.row_ind a)
    have := card_sdiff_add_card_inter ((row L a).biUnion L) (longerRows L)
    have := card_le_card (show (row L a).biUnion L ∩ longerRows L ⊆ longerRows L
      from inter_subset_right)
    omega
  have low := sum_le_sum each
  rw [sum_const,smul_eq_mul] at low
  rw [meetings,card_biUnion sep]
  exact low

theorem net (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (t : (blank L).card = 3)
    (s : (∑ x, (L x).card) = 39) :
    14 + (∑ K ∈ pairs, pairLoss L K) ≤
      (∑ K ∈ pairs, pairBonus L K) + (singleMeetings L).card := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      6 + (if a ∈ longerRows L then 1 else 0) + (if a ∈ tall L then 1 else 0) =
        (row L a).card := by
    have := long a
    have := h.thin.cap _ (subset_univ _) (h.row_ind a)
    simp only [longerRows,tall,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have count := sum_congr rfl each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,filter_mem_eq_inter,univ_inter,Frozen.sum_rows,s] at count
  have sub : tall L ⊆ longerRows L := by
    intro a m
    have high : 8 ≤ (row L a).card := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := card_le_card sub
  have low := count_meetings h
  rw [card_sdiff_of_subset sub] at low
  have split := card_filter_add_card_filter_not (s := meetings L) (p := Repeated L)
  have := repeated_bound h t s _ (meetings_sub L)
  have bound := pair_charges h p long
  unfold singleMeetings
  rcases (show ((longerRows L).card = 3 ∧ (tall L).card = 0) ∨
      ((longerRows L).card = 2 ∧ (tall L).card = 1) by omega) with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r] at low bound
    rw [show Nat.choose 3 2 = 3 by decide,show Nat.choose 0 2 = 0 by decide] at bound
    change 3 ≤ (meetings L).card at low
    omega
  rw [l,r] at low bound
  rw [show Nat.choose 2 2 = 1 by decide,show Nat.choose 1 2 = 0 by decide] at bound
  change 2 ≤ (meetings L).card at low
  omega

end Erdos151.MarkSums.Bonus94
