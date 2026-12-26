import MathProofs.Erdos151.RamseySecondCut

/-! At 21 vertices and 49 edges equality in the deletion sum forces
a two-regular set of seven vertices. Two adjacent vertices of this set
supply four independent vertices with no further neighbors in the set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

structure Floor21 (G : SimpleGraph V) (S : Finset V) : Prop where
  thin : Thin G S 6
  size : S.card = 21
  edges : mass G S = 98

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w x y : V}

namespace Floor21

theorem tight (h : Floor21 G S) (m : v ∈ S) :
    ((neighborsIn G S v).card = 4 ∧ mass G (dual G S v) = 62) ∨
    ((neighborsIn G S v).card = 5 ∧ mass G (dual G S v) = 50) := by
  have each (z) (u : z ∈ S) : 6 * (neighborsIn G S z).card + 70 ≤
      mass G (dual G S z) + 2 * ((neighborsIn G S z).card * (neighborsIn G S z).card) := by
    have t := dual_size (G := G) u
    obtain ⟨l,b⟩ := edge_bounds 5 (by decide) (h.thin.away u)
    change (dual G S z).card < 18 at l
    have hi := h.thin.deg u
    have n := h.size
    have lo : 3 ≤ (neighborsIn G S z).card := by omega
    rw [show (dual G S z).card = 21 - ((neighborsIn G S z).card + 1) by omega] at b
    generalize (neighborsIn G S z).card = d at *
    interval_cases d <;> norm_num [edgeFloor,entry,coefficients,List.getD] at b ⊢ <;> omega
  have t := each v m
  have eq := sum_congr (s₁ := S) rfl (fun _ u => h.thin.mass_split u)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.size,h.edges] at eq
  have rev : mass G (dual G S v) + 2 * ((neighborsIn G S v).card * (neighborsIn G S v).card)
      ≤ 6 * (neighborsIn G S v).card + 70 := by
    by_contra! lt
    have p := sum_lt_sum each ⟨v,m,lt⟩
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,
      ← mul_sum,← rowsum_total,h.size,← mass,h.edges] at p
    omega
  have sz := dual_size (G := G) m
  obtain ⟨l,b⟩ := edge_bounds 5 (by decide) (h.thin.away m)
  change (dual G S v).card < 18 at l
  have hi := h.thin.deg m
  have n := h.size
  have lo : 3 ≤ (neighborsIn G S v).card := by omega
  rw [show (dual G S v).card = 21 - ((neighborsIn G S v).card + 1) by omega] at b
  generalize (neighborsIn G S v).card = d at *
  interval_cases d <;> norm_num [edgeFloor,entry,coefficients,List.getD] at b rev t ⊢ <;> omega

def low (G : SimpleGraph V) (S : Finset V) := S.filter fun z => (neighborsIn G S z).card = 4

omit [Fintype V] in
theorem partition (G : SimpleGraph V) (S : Finset V) (v : V) :
    (neighborsIn G (low G S) v).card + (neighborsIn G (tops G S) v).card ≤
      (neighborsIn G S v).card := by
  have sep : Disjoint (neighborsIn G (low G S) v) (neighborsIn G (tops G S) v) := by
    apply disjoint_left.mpr
    intro z l r
    have := (mem_filter.mp (mem_neighbors.mp l).1).2
    have := (mem_filter.mp (mem_neighbors.mp r).1).2
    omega
  rw [← card_union_of_disjoint sep]
  exact card_le_card (union_subset (filter_subset_filter _ (filter_subset _ _))
    (filter_subset_filter _ (filter_subset _ _)))

theorem counts (h : Floor21 G S) (m : v ∈ S) :
    ((neighborsIn G S v).card = 4 ∧ (neighborsIn G (low G S) v).card = 2 ∧
      (neighborsIn G (tops G S) v).card = 2) ∨
    ((neighborsIn G S v).card = 5 ∧ (neighborsIn G (low G S) v).card = 1) := by
  have part : (neighborsIn G (low G S) v).card + (neighborsIn G (tops G S) v).card =
      (neighborsIn G S v).card := by
    refine le_antisymm (partition G S v) ?_
    apply le_trans (card_le_card (t := neighborsIn G (low G S) v ∪ neighborsIn G (tops G S) v) ?_)
      (card_union_le _ _)
    intro z u
    obtain ⟨a,b⟩ := mem_neighbors.mp u
    rcases h.tight a with p|p
    · exact mem_union_left _ (mem_neighbors.mpr ⟨mem_filter.mpr ⟨a,p.1⟩,b⟩)
    exact mem_union_right _ (mem_neighbors.mpr ⟨mem_filter.mpr ⟨a,p.1⟩,b⟩)
  have each (z) (u : z ∈ neighborsIn G S v) : (neighborsIn G S z).card =
      4 + if z ∈ tops G S then 1 else 0 := by
    have a := (mem_neighbors.mp u).1
    simp only [tops,mem_filter,a,true_and]
    rcases h.tight a with p|p <;> rw [p.1] <;> decide
  have e : neighborsIn G S v ∩ tops G S = neighborsIn G (tops G S) v := by
    ext z
    simp only [mem_inter,mem_neighbors,tops,mem_filter]
    tauto
  have t := h.thin.mass_split m
  rw [h.edges,rowsum,sum_congr rfl each,sum_add_distrib,sum_const,smul_eq_mul,
    ← card_filter,filter_mem_eq_inter,e] at t
  rcases h.tight m with p|p <;> omega

theorem seven (h : Floor21 G S) : (low G S).card = 7 := by
  have each (z) (u : z ∈ S) : (neighborsIn G S z).card + (if z ∈ low G S then 1 else 0) = 5 := by
    simp only [low,mem_filter,u,true_and]
    rcases h.tight u with p|p <;> rw [p.1] <;> decide
  have t := sum_congr rfl each
  rw [sum_add_distrib,← mass,h.edges,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show low G S ⊆ S from filter_subset _ _),sum_const,smul_eq_mul,h.size] at t
  omega

theorem separate (h : Floor21 G S) (a : v ∈ low G S) (b : w ∈ low G S)
    (e : G.Adj v w) (i : x ∈ neighborsIn G (tops G S) v)
    (j : y ∈ neighborsIn G (tops G S) w) : ¬ G.Adj x y := by
  obtain ⟨mv,dv⟩ := mem_filter.mp a
  obtain ⟨mw,dw⟩ := mem_filter.mp b
  obtain ⟨tx,vx⟩ := mem_neighbors.mp i
  obtain ⟨ty,wy⟩ := mem_neighbors.mp j
  obtain ⟨mx,dx⟩ := mem_filter.mp tx
  obtain ⟨my,dy⟩ := mem_filter.mp ty
  have u : w ∈ dual G S x := mem_dual.mpr ⟨mw,by rintro rfl; omega,h.thin.tf mv mx mw vx e⟩
  have t := dual_size (G := G) mx
  have n := h.size
  have f := h.tight mx
  have := (h.thin.away mx).min15 (by omega) (by omega) u
  have := degree_split u
  intro xy
  have p : ({v,y} : Finset V) ⊆ label G S x w := by
    apply insert_subset (mem_label.mpr ⟨mv,vx.symm,e.symm⟩)
    exact singleton_subset_iff.mpr (mem_label.mpr ⟨my,xy,wy⟩)
  have ne : v ≠ y := by rintro rfl; omega
  have := card_le_card p
  rw [card_pair_eq_two_iff.mpr ne] at this
  omega

theorem impossible (h : Floor21 G S) : False := by
  let D := low G S
  let H := tops G S
  have sub : D ⊆ S := filter_subset _ _
  have size : D.card = 7 := h.seven
  have reg : Uniform G D 2 := by
    intro x p
    obtain ⟨m,d⟩ := mem_filter.mp p
    rcases h.counts m with t | t
    · exact t.2.1
    omega
  have two (x) (p : x ∈ D) : (neighborsIn G H x).card = 2 := by
    obtain ⟨m,d⟩ := mem_filter.mp p
    rcases h.counts m with t | t
    · exact t.2.2
    omega
  obtain ⟨v,a⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨w,u⟩ := card_pos.mp (show 0 < (neighborsIn G D v).card by rw [reg v a]; decide)
  obtain ⟨b,e⟩ := mem_neighbors.mp u
  let T := (D.erase v).erase w
  have wb := mem_erase.mpr ⟨e.ne.symm,b⟩
  have sz : T.card = 5 := by
    unfold T
    rw [card_erase_of_mem wb,card_erase_of_mem a,size]
  have massT : mass G T = 8 := by
    have p := mass_erase G a
    have q := mass_erase G wb
    have r : neighborsIn G (D.erase v) w = (neighborsIn G D w).erase v := by
      ext i
      simp only [mem_neighbors,mem_erase,and_assoc]
    rw [reg.count,size,reg v a] at p
    rw [r,card_erase_of_mem (mem_neighbors.mpr ⟨a,e.symm⟩),reg w b] at q
    unfold T
    omega
  let B := neighborsIn G H v ∪ neighborsIn G H w
  have sep : Disjoint (neighborsIn G H v) (neighborsIn G H w) := by
    apply disjoint_left.mpr
    intro z i j
    exact h.thin.tf (sub a) (sub b) (mem_filter.mp (mem_neighbors.mp i).1).1 e
      (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
  have four : B.card = 4 := by
    unfold B
    rw [card_union_of_disjoint sep,two v a,two w b]
  have hi {x} (i : x ∈ B) : x ∈ S ∧ (neighborsIn G S x).card = 5 := by
    rcases mem_union.mp i with p|p <;> exact mem_filter.mp (mem_neighbors.mp p).1
  have ind : Independent G B := by
    intro x y i j adj
    have mx := (hi i).1
    have my := (hi j).1
    rcases mem_union.mp i with p|p <;> rcases mem_union.mp j with q|q
    · exact h.thin.tf (sub a) mx my (mem_neighbors.mp p).2 (mem_neighbors.mp q).2 adj
    · exact h.separate a b e p q adj
    · exact h.separate b a e.symm p q adj
    exact h.thin.tf (sub b) mx my (mem_neighbors.mp p).2 (mem_neighbors.mp q).2 adj
  have inc : T ⊆ S := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
  have cross {x y} (i : x ∈ B) (j : y ∈ T) : ¬ G.Adj x y := by
    obtain ⟨nw,j'⟩ := mem_erase.mp j
    obtain ⟨nv,d⟩ := mem_erase.mp j'
    obtain ⟨m,z⟩ := hi i
    have one : (neighborsIn G D x).card ≤ 1 := by
      rcases h.counts m with t|t
      · omega
      exact t.2.le
    intro edge
    have unique {z} (p : z ∈ neighborsIn G D x) := card_le_one_iff.mp one (mem_neighbors.mpr ⟨d,edge⟩) p
    rcases mem_union.mp i with p|p
    · exact nv (unique (mem_neighbors.mpr ⟨a,(mem_neighbors.mp p).2.symm⟩))
    exact nw (unique (mem_neighbors.mpr ⟨b,(mem_neighbors.mp p).2.symm⟩))
  have thin : Thin G T 2 := by
    refine ⟨(h.thin.restrict inc).tf,?_⟩
    intro I s free
    have dis : Disjoint B I := by
      apply disjoint_left.mpr
      intro x i j
      have d := (mem_filter.mp (mem_erase.mp (mem_erase.mp (s j)).2).2).2
      have := (hi i).2
      omega
    have cap := h.thin.cap (B ∪ I) (union_subset (fun _ i => (hi i).1) (s.trans inc)) (by
      intro x y i j adj
      rcases mem_union.mp i with p|p <;> rcases mem_union.mp j with q|q
      · exact ind p q adj
      · exact cross p (s q) adj
      · exact cross q (s p) adj.symm
      exact free p q adj)
    rw [card_union_of_disjoint dis,four] at cap
    omega
  have f := (edge_bounds 2 (by decide) thin).2
  rw [sz,massT] at f
  exact absurd f (by decide)

end Floor21

theorem Thin.fifty_edges (h : Thin G S 6) (n : S.card = 21) : 100 ≤ mass G S := by
  have b := (edge_bounds 6 (by decide) h).2
  rw [n] at b
  change 98 ≤ mass G S at b
  obtain ⟨_,eq⟩ := mass_even G S
  by_contra! small
  exact Floor21.impossible ⟨h,n,by omega⟩

end Erdos151
