import MathProofs.Erdos151.RamseySixteenLocal

/-! At a low root, the two vertices in the row of its low partner
must each see a distant vertex. These are their only possible neighbors
of degree four in the cut. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S D P : Finset V} {v w x y z : V}

/-- Two independent vertices in a graph of cap three can jointly
miss at most two vertices in a disjoint set. -/
theorem Thin.pair_contacts (h : Thin G (D ∪ P) 3) (dis : Disjoint D P)
    (ind : Independent G P) (size : P.card = 2) :
    D.card ≤ (∑ x ∈ P, (neighborsIn G D x).card) + 2 := by
  let B := P.biUnion (neighborsIn G D)
  have sub : B ⊆ D := by
    intro a i
    obtain ⟨_,_,t⟩ := mem_biUnion.mp i
    exact (mem_neighbors.mp t).1
  have small : (D \ B).card ≤ 2 := by
    by_contra! many
    have s : D \ B ⊆ D ∪ P := sdiff_subset.trans subset_union_left
    obtain ⟨I,j,n,f⟩ := pair_of_three (h.restrict s).tf many
    have miss {a b} (u : a ∈ I) (t : b ∈ P) (e : G.Adj b a) : False :=
      (mem_sdiff.mp (j u)).2 (mem_biUnion.mpr
        ⟨b,t,mem_neighbors.mpr ⟨(mem_sdiff.mp (j u)).1,e⟩⟩)
    have both : Independent G (I ∪ P) := by
      intro a b i k e
      rcases mem_union.mp i with p|p <;> rcases mem_union.mp k with q|q
      · exact f p q e
      · exact miss p q e.symm
      · exact miss q p e
      exact ind p q e
    have cap := h.cap _ (union_subset (j.trans s) subset_union_right) both
    rw [card_union_of_disjoint (dis.mono_left (j.trans sdiff_subset)),n,size] at cap
    omega
  have cost : B.card ≤ ∑ x ∈ P, (neighborsIn G D x).card := card_biUnion_le
  rw [card_sdiff_of_subset sub] at small
  omega

namespace Tight16
variable [Fintype V]

theorem distant_lower (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3) :
    4 ≤ (distant G S v).card := by
  obtain ⟨_,_,_,t,_⟩ := h.partner m d
  have := h.thin.distant_count m
  have := h.size
  omega

/-- A row made of vertices of degree at most four consists entirely
of private vertices of degree three in the cut. -/
theorem private_row (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (i : w ∈ neighborsIn G S v) (q : x ∈ neighborsIn G (dual G S v) w)
    (small : (neighborsIn G S x).card ≤ 4) :
    label G S v x = {w} ∧ (neighborsIn G (dual G S v) x).card = 3 := by
  obtain ⟨u,a⟩ := mem_neighbors.mp q
  have t : w ∈ label G S v x := mem_neighbors.mpr ⟨i,a.symm⟩
  have := (h.thin.away m).min12 (h.cut m d).1 u
  have := degree_split u
  have := card_pos.mpr (show (label G S v x).Nonempty from ⟨w,t⟩)
  exact ⟨(eq_of_subset_of_card_le (singleton_subset_iff.mpr t)
    (by rw [card_singleton]; omega)).symm,by omega⟩

theorem row_cap (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (i : w ∈ neighborsIn G S v)
    (small : ∀ x ∈ neighborsIn G (dual G S v) w, (neighborsIn G S x).card ≤ 4) :
    Thin G (distant G S v ∪ neighborsIn G (dual G S v) w) 3 ∧
    Disjoint (distant G S v) (neighborsIn G (dual G S v) w) ∧
    Independent G (neighborsIn G (dual G S v) w) := by
  have sub : distant G S v ∪ neighborsIn G (dual G S v) w ⊆ dual G S v :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨⟨((h.thin.away m).restrict sub).tf,?_⟩,?_,
    (neighbors_independent h.thin.tf (mem_neighbors.mp i).1).subset
      (filter_subset_filter _ sdiff_subset)⟩
  · intro I s ind
    have keep (a) (u : a ∈ I) : label G S v a ⊆ {w} := by
      rcases mem_union.mp (s u) with t|t
      · rw [card_eq_zero.mp (mem_filter.mp t).2]
        exact empty_subset _
      exact (h.private_row m d i t (small a t)).1.subset
    have bound := h.thin.substitute m (s.trans sub) ind keep
    rw [card_singleton] at bound
    omega
  apply disjoint_left.mpr
  intro a u t
  have no := (mem_filter.mp u).2
  rw [(h.private_row m d i t (small a t)).1,card_singleton] at no
  omega

theorem low_neighbors (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (i : w ∈ neighborsIn G S v) : (neighborsIn G S w).card ≤ 4 := by
  obtain ⟨a,_,t,_,other⟩ := h.partner m d
  by_cases eq : w = a
  · rw [eq,t]
    decide
  exact (other _ (mem_erase.mpr ⟨eq,i⟩)).le

theorem mate_small (h : Tight16 G S) (i : w ∈ neighborsIn G S v)
    (t : (neighborsIn G S w).card = 3) (x) (q : x ∈ neighborsIn G (dual G S v) w) :
    (neighborsIn G S x).card ≤ 4 := by
  obtain ⟨u,a⟩ := mem_neighbors.mp q
  exact h.low_neighbors (mem_neighbors.mp i).1 t (mem_neighbors.mpr ⟨(mem_dual.mp u).1,a⟩)

/-- A distant neighbor of a member of the partner row has degree
four in the cut. Otherwise it and the partner share a neighbor. -/
theorem distant_high (h : Tight16 G S) (i : w ∈ neighborsIn G S v)
    (t : (neighborsIn G S w).card = 3) (q : x ∈ neighborsIn G (dual G S v) w)
    (j : y ∈ neighborsIn G (distant G S v) x) :
    y ∈ neighborsIn G (dual G S v) x ∧ 4 ≤ (neighborsIn G (dual G S v) y).card := by
  obtain ⟨u,a⟩ := mem_neighbors.mp q
  obtain ⟨b,c⟩ := mem_neighbors.mp j
  obtain ⟨r,s⟩ := mem_filter.mp b
  have ne : w ≠ y := by rintro rfl; exact (mem_dual.mp r).2.2 (mem_neighbors.mp i).2
  have := h.separate (mem_dual.mp u).1 (mem_neighbors.mpr ⟨(mem_neighbors.mp i).1,a.symm⟩)
    (mem_neighbors.mpr ⟨(mem_dual.mp r).1,c⟩) ne t
  have := degree_split r
  exact ⟨mem_neighbors.mpr ⟨r,c⟩,by omega⟩

theorem mate_counts (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (i : w ∈ neighborsIn G S v) (t : (neighborsIn G S w).card = 3) :
    (distant G S v).card = 4 ∧ ∀ x ∈ neighborsIn G (dual G S v) w,
      (neighborsIn G (distant G S v) x).card = 1 := by
  obtain ⟨n,e,_⟩ := h.cut m d
  have small := h.mate_small i t
  obtain ⟨cap,dis,ind⟩ := h.row_cap m d i small
  have size : (neighborsIn G (dual G S v) w).card = 2 := by
    have := h.thin.row_size m i
    omega
  have low := cap.pair_contacts dis ind size
  have each (x) (q : x ∈ neighborsIn G (dual G S v) w) :
      (neighborsIn G (distant G S v) x).card ≤ 1 := by
    have three := (h.private_row m d i q (small x q)).2
    apply le_trans _ ((h.thin.away m).high12 n e (mem_neighbors.mp q).1 three)
    exact card_le_card fun _ j => mem_filter.mpr (h.distant_high i t q j)
  have top := sum_le_sum each
  rw [sum_const,smul_eq_mul,size] at top
  have := h.distant_lower m d
  refine ⟨by omega,?_⟩
  intro x q
  by_contra ne
  have strict := sum_lt_sum each ⟨x,q,lt_of_le_of_ne (each x q) ne⟩
  rw [sum_const,smul_eq_mul,size] at strict
  omega

theorem simple (h : Tight16 G S) (m : v ∈ S) (d : (neighborsIn G S v).card = 3)
    (q : z ∈ dual G S v) : (label G S v z).card ≤ 1 := by
  obtain ⟨_,i,t,_,_⟩ := h.partner m d
  have size := (h.mate_counts m d i t).1
  have each (a) (_ : a ∈ dual G S v) : 1 ≤ (label G S v a).card +
      if (label G S v a).card = 0 then 1 else 0 := by split <;> omega
  by_contra! big
  have strict := sum_lt_sum each ⟨z,q,by omega⟩
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter] at strict
  obtain ⟨n,_,sum⟩ := h.cut m d
  unfold distant at size
  omega

/-- A vertex of degree five would need a contact in every low
vertex's neighborhood, but the partner row has spent its high contact. -/
theorem maximum (h : Tight16 G S) (sz : z ∈ S) : (neighborsIn G S z).card ≤ 4 := by
  by_contra! big
  obtain ⟨v,m,d⟩ := h.low
  obtain ⟨w,i,t,_,_⟩ := h.partner m d
  obtain ⟨sw,a⟩ := mem_neighbors.mp i
  have away {b} (s : b ∈ S) (r : (neighborsIn G S b).card = 3) : z ∈ dual G S b :=
    mem_dual.mpr ⟨sz,by rintro rfl; omega,fun f =>
      (not_le.mpr big) (h.low_neighbors s r (mem_neighbors.mpr ⟨sz,f⟩))⟩
  have u := away m d
  have l := away sw t
  have pos : 0 < (label G S v z).card := by
    have := (h.thin.away m).deg u
    have := degree_split u
    omega
  obtain ⟨x,j⟩ := card_pos.mp pos
  obtain ⟨sx,b,c⟩ := mem_label.mp j
  have q : x ∈ neighborsIn G (dual G S w) v := by
    have ix : x ∈ neighborsIn G S v := mem_neighbors.mpr ⟨sx,b⟩
    rw [h.thin.row sw (mem_neighbors.mpr ⟨m,a.symm⟩)]
    exact mem_erase.mpr ⟨by rintro rfl; exact (mem_dual.mp l).2.2 c.symm,ix⟩
  have k : v ∈ neighborsIn G S w := mem_neighbors.mpr ⟨m,a.symm⟩
  have count := (h.mate_counts sw t k d).2 x q
  obtain ⟨y,r⟩ := card_pos.mp (show 0 < (neighborsIn G (distant G S w) x).card by omega)
  obtain ⟨n,e,_⟩ := h.cut sw t
  have three := (h.private_row sw t k q (h.mate_small k d x q)).2
  have one := (h.thin.away sw).high12 n e (mem_neighbors.mp q).1 three
  have zhigh : 4 ≤ (neighborsIn G (dual G S w) z).card := by
    have := degree_split l
    have := h.simple sw t l
    omega
  have eq : z = y := card_le_one_iff.mp one
    (mem_filter.mpr ⟨mem_neighbors.mpr ⟨l,c.symm⟩,zhigh⟩)
    (mem_filter.mpr (h.distant_high k d q r))
  have zero := (mem_filter.mp (mem_neighbors.mp r).1).2
  rw [← eq] at zero
  have := degree_split l
  have := (h.thin.away sw).deg l
  omega

end Tight16
end Erdos151
