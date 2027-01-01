import MathProofs.Erdos151.RamseyEdges

/-! Even before saturation, a triangle-free graph on 43 vertices with
independence number at most nine has minimum degree at least seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G F A B : SimpleGraph V} {S R T : Finset V} {v w x y : V}

theorem Thin.unsaturated_count (h : Thin G S 9) (m : v ∈ S) :
    2 * (dual G S v).card + (neighborsIn G S v).card ≤
      rowsum G S v + (singles G S v).card + 2 * (distant G S v).card := by
  have each (i) (_ : i ∈ dual G S v) : 2 ≤ (label G S v i).card +
      (if (label G S v i).card = 1 then 1 else 0) +
      if (label G S v i).card = 0 then 2 else 0 := by
    split <;> split <;> omega
  have n := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← sum_filter,
    ← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at n
  have := h.cross m
  unfold singles distant
  omega

theorem distant_low (h : Thin G S 9) (m : v ∈ S) {i : V} (t : i ∈ distant G S v) :
    (neighborsIn G S i).card ≤ 8 := by
  obtain ⟨p,e⟩ := mem_filter.mp t
  rw [← degree_split p,e,add_zero]
  exact (h.away m).deg p

/-- In the estimate for vertices outside T, charge one missing incidence
for every distant vertex. -/
theorem Thin.outside_distant (h : Thin G S 9) (m : v ∈ S) (s : T ⊆ S)
    (dis : Disjoint T (distant G S v)) :
    mass G S + T.card * 9 + (distant G S v).card ≤
      S.card * 9 + ∑ x ∈ T, (neighborsIn G S x).card := by
  have sub : distant G S v ⊆ S \ T := fun i t => mem_sdiff.mpr
    ⟨(mem_dual.mp (mem_filter.mp t).1).1,fun e => disjoint_left.mp dis e t⟩
  have each (x) (u : x ∈ S \ T) :
      (neighborsIn G S x).card + (if x ∈ distant G S v then 1 else 0) ≤ 9 := by
    split
    · exact Nat.succ_le_succ (distant_low h m ‹_›)
    · exact h.deg (mem_sdiff.mp u).1
  have le := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,card_sdiff_of_subset s,
    Nat.sub_mul] at le
  have a := sum_sdiff (f := fun x => (neighborsIn G S x).card) s
  have := Nat.mul_le_mul_right 9 (card_le_card s)
  unfold mass
  omega

variable [Fintype V]

theorem Thin.seven43 (h : Thin G S 9) (n : S.card = 43) (m : v ∈ S) :
    7 ≤ (neighborsIn G S v).card := by
  by_contra! small
  have d : (neighborsIn G S v).card = 6 := by
    have := (h.away m).excludes (ramsey_nine _)
    have := dual_size (G := G) m
    omega
  have q : (dual G S v).card = 36 := by have := dual_size (G := G) m; omega
  have lb := (edge_bounds 9 (by decide) h).2
  rw [n] at lb
  change 374 ≤ mass G S at lb
  have a := h.unsaturated_count m
  have b := h.private_total m
  have c := (edge_bounds 8 (by decide) (h.away m)).2
  rw [q] at c
  change 280 ≤ mass G (dual G S v) at c
  have eq := h.mass_split m
  rw [d] at a b
  have up : mass G S + (distant G S v).card ≤ 330 + rowsum G S v := by
    have sub : insert v (neighborsIn G S v) ⊆ S := insert_subset m (filter_subset _ _)
    have dis : Disjoint (insert v (neighborsIn G S v)) (distant G S v) := by
      apply disjoint_left.mpr
      intro i t u
      have p := (mem_sdiff.mp (mem_filter.mp u).1).2
      exact p t
    have p := h.outside_distant m sub dis
    have out : v ∉ neighborsIn G S v := fun t => (mem_neighbors.mp t).2.ne rfl
    rw [sum_insert out,card_insert_of_notMem out,d,n] at p
    unfold rowsum
    omega
  omega

/-- The graph here need not be saturated. This is important when
restricting a color or deleting a neighbor of a specified vertex. -/
def DegreeBound (V : Type*) (r a : ℕ) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V} {v}, Thin G S 9 → r ≤ S.card → v ∈ S →
    a ≤ (neighborsIn G S v).card

theorem degree43 : DegreeBound V 43 7 := by
  intro G S v h n m
  obtain ⟨T,i,s,t⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr m)
    (by simp : ({v} : Finset V).card ≤ 43) n
  exact ((h.restrict s).seven43 t (singleton_subset_iff.mp i)).trans
    (card_le_card (filter_subset_filter _ s))

omit [Fintype V] in
theorem DegreeBound.next {a r : ℕ} (d : DegreeBound V r (a + 1)) :
    DegreeBound V (r + 1) (a + 2) := by
  intro G S v h n m
  have low := d h (by omega) m
  obtain ⟨w,p⟩ := card_pos.mp (show 0 < (neighborsIn G S v).card by omega)
  obtain ⟨mw,e⟩ := mem_neighbors.mp p
  have t := d (h.restrict (erase_subset w S)) (by rw [card_erase_of_mem mw]; omega)
    (mem_erase.mpr ⟨e.ne,m⟩)
  have eq : neighborsIn G (S.erase w) v = (neighborsIn G S v).erase w := by
    ext x
    simp only [mem_neighbors,mem_erase,and_assoc]
  rw [eq,card_erase_of_mem p] at t
  omega

theorem DegreeBound.excludes_two_more {r : ℕ} (d : DegreeBound V r 7)
    (odd : r = 41 ∨ r = 43) (S : Finset V) : RamseyOn S (r + 2) 10 := by
  apply ramsey_of_saturated (k := 9)
  intro G U n h
  have reg : Uniform G U 9 := fun _ u =>
    Nat.le_antisymm (h.toThin.deg u) (DegreeBound.next (a := 7) d.next h.toThin n.ge u)
  obtain ⟨_,eq⟩ := mass_even G U
  rw [reg.count,n] at eq
  omega

end Erdos151
