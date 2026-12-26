import MathProofs.Erdos151.RamseyActiveFloors
import MathProofs.Erdos151.RamseyActiveBasic

/-! In a colorable residual, count the surviving vertices of the original
core in both augmented colors. An independent set among them costs at
most four outside contacts per member. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F A B : SimpleGraph V} {R I : Finset V} {x y : V} {k m t : ℕ}

variable [Fintype V]

/-- Complete an independent set of active vertices in the same color. -/
theorem extend (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (sub : A ≤ G) (h : Thin A R k) (i : I ⊆ active F R) (ind : Independent A I)
    (ram : RamseyOn R m t) (size : m + (active F R).card + I.card * 4 ≤ R.card)
    (many : k < I.card + t) : False := by
  let N := fun v => neighborsIn A (R \ active F R) v
  have four (v) (u : v ∈ I) : (N v).card ≤ 4 := by
    obtain ⟨_,w,f⟩ := mem_filter.mp (i u)
    apply le_trans _ (outside_four core hk bd f)
    apply card_le_card
    intro z j
    obtain ⟨r,e⟩ := mem_neighbors.mp j
    obtain ⟨s,no⟩ := mem_sdiff.mp r
    exact mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,sub e⟩,fun a =>
      no (mem_filter.mpr ⟨s,v,(mem_neighbors.mp a).2.symm⟩)⟩
  let U := (R \ active F R) \ I.biUnion N
  have room : m ≤ U.card := by
    have loss := card_biUnion_le_card_mul I N 4 four
    have inc : I.biUnion N ⊆ R \ active F R := by
      intro z j
      obtain ⟨v,_,a⟩ := mem_biUnion.mp j
      exact (mem_neighbors.mp a).1
    unfold U
    rw [card_sdiff_of_subset inc,card_sdiff_of_subset (active_sub F R)]
    omega
  obtain ⟨T,s,n⟩ := exists_subset_card_eq room
  have out : T ⊆ R \ active F R := s.trans sdiff_subset
  have r : T ⊆ R := out.trans sdiff_subset
  obtain ⟨J,j,count,free⟩ := ram A h.tf T r n
  have dis : Disjoint I J := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (out (j b))).2 (i a)
  have cross {v z} (a : v ∈ I) (b : z ∈ J) : ¬ A.Adj v z := fun e =>
    (mem_sdiff.mp (s (j b))).2 (mem_biUnion.mpr ⟨v,a,mem_neighbors.mpr ⟨out (j b),e⟩⟩)
  have cap := h.cap (I ∪ J) (union_subset (i.trans (active_sub F R)) (j.trans r)) (by
    intro v z a b e
    rcases mem_union.mp a with l|l <;> rcases mem_union.mp b with q|q
    · exact ind l q e
    · exact cross l q e
    · exact cross q l e.symm
    exact free l q e)
  rw [card_union_of_disjoint dis,count] at cap
  omega

theorem nine35 (p : Inputs V) (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 35) (live : ActiveIn F R) : FreeIn G R 9 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    have h := c.augmented_thin (k := 8) bad
    have a := p.edges35 h n
    have b := p.edges35 (c.flip.augmented_thin (k := 8) bad) n
    have lim := budget (k := 8) core hk bd c bad
    have ub : (active F R).card ≤ 4 := by omega
    by_cases few : (active F R).card ≤ 2
    · obtain ⟨v,u⟩ := card_pos.mp (active_pos live)
      exact extend core hk bd (augment_le c.red) h (singleton_subset_iff.mpr u) (one_independent _ v) (p.eight29 R)
        (by rw [card_singleton]; omega) (by rw [card_singleton]; decide)
    obtain ⟨I,i,s,ind⟩ := pair_of_three (h.restrict (active_sub F R)).tf (by omega)
    exact extend core hk bd (augment_le c.red) h i ind (p.seven23 R) (by omega) (by omega)
  exact uncolored_nine_from hk (by decide : 3 ≤ 29) p.eight29 (by omega) col

theorem ten42 (p : Inputs V) (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 42) (live : ActiveIn F R) : FreeIn G R 10 := by
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    by_contra bad
    have h := c.augmented_thin (k := 9) bad
    have a := p.edges42 h n
    have b := p.edges42 (c.flip.augmented_thin (k := 9) bad) n
    have lim := budget (k := 9) core hk bd c bad
    have ub : (active F R).card ≤ 7 := by omega
    by_cases few : (active F R).card ≤ 2
    · obtain ⟨v,u⟩ := card_pos.mp (active_pos live)
      exact extend core hk bd (augment_le c.red) h (singleton_subset_iff.mpr u) (one_independent _ v) (p.nine36 R)
        (by rw [card_singleton]; omega) (by rw [card_singleton]; decide)
    by_cases mid : (active F R).card ≤ 5
    · obtain ⟨I,i,s,ind⟩ := pair_of_three (h.restrict (active_sub F R)).tf (by omega)
      exact extend core hk bd (augment_le c.red) h i ind (p.eight29 R) (by omega) (by omega)
    obtain ⟨I,i,s,ind⟩ := triple_of_six (h.restrict (active_sub F R)).tf (by omega)
    exact extend core hk bd (augment_le c.red) h i ind (p.seven23 R) (by omega) (by omega)
  exact ten_of_uncolored hk (by omega) col

end Erdos151.ActiveCuts
