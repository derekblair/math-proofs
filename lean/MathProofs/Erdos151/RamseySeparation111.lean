import MathProofs.Erdos151.RamseyLinkedRows110

/-! The surviving doubles after deleting a minimum. Separation on
22 vertices bounds the number of fours even when a complementary
pair survives. This removes the degree conditions on the outsiders. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Separation111

variable {V : Type*} {A : SimpleGraph V} {S C M T R : Finset V} {x : V}

/-- Each surviving double has a mark left. This includes the
complementary pair, which would have both marks left. -/
private theorem few [Fintype V] (h : Linked110.Labels A S C M) (i : x ∈ C)
    (n : (dual A S x).card = 22) (sub : R ⊆ C ∩ dual A S x) :
    (R.filter fun y => (neighborsIn A (dual A S x) y).card = 4).card ≤ 2 := by
  let U := M \ neighborsIn A M x
  have two : U.card = 2 := by
    unfold U
    rw [card_sdiff_of_subset (show neighborsIn A M x ⊆ M from filter_subset _ _),h.four,h.two x i]
  have inc : U ⊆ dual A S x := by
    intro z p
    obtain ⟨u,no⟩ := mem_sdiff.mp p
    exact mem_dual.mpr ⟨h.marks u,fun e => disjoint_left.mp h.dis i (e ▸ u),
      fun e => no (mem_neighbors.mpr ⟨u,e⟩)⟩
  have hit (y) (j : y ∈ R) : (neighborsIn A U y).Nonempty := by
    obtain ⟨r,v⟩ := mem_inter.mp (sub j)
    by_contra no
    have same : neighborsIn A M y = neighborsIn A M x := by
      refine eq_of_subset_of_card_le ?_ (by rw [h.two y r,h.two x i])
      intro z p
      obtain ⟨m,e⟩ := mem_neighbors.mp p
      by_contra miss
      exact no ⟨z,mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨m,miss⟩,e⟩⟩
    exact (mem_dual.mp v).2.1 (h.unique r i same)
  rw [← two]
  refine Linked110.fours (h.thin.away (h.sub i)) n ?_ inc ?_ ?_
  · exact fun _ j => (mem_inter.mp (sub (mem_filter.mp j).1)).2
  · exact fun _ j => (mem_filter.mp j).2
  · exact fun y j => hit y (mem_filter.mp j).1

/-- The count needs just three losses on the surviving doubles.
If d is below four the cap-five order bound gives a stronger estimate. -/
private theorem arithmetic {r d total inner rest f : ℕ}
    (size : r = 3 ∨ r = 4) (small : d ≤ 4) (split : rest + inner = total)
    (outside : (5-r)*d ≤ rest) (low : r*8 + 3 ≤ inner + r*d)
    (cost : r*5 + 3 ≤ inner + f) (fewFour : d = 4 → f ≤ 2) :
    21 + r ≤ total := by
  rcases size with rfl|rfl
  · change 2*d ≤ rest at outside
    omega
  change 1*d ≤ rest at outside
  omega

set_option maxHeartbeats 1000000 in
theorem degree_sum [Fintype V] (h : Linked110.Labels A S C M)
    (sub : T ⊆ C) (ind : Independent A T) : 20 + T.card ≤ links A C S := by
  obtain ⟨x,i,least⟩ := exists_min_image C (fun y => (neighborsIn A S y).card)
    (card_pos.mp (by rw [h.five]; decide))
  have five := h.five
  have bound := card_le_card sub
  have all := sum_le_sum (s := C) fun y j => least y j
  rw [sum_const,smul_eq_mul,five] at all
  unfold links
  by_cases small : (neighborsIn A S x).card ≤ 4
  · let R := C ∩ dual A S x
    let W := (C.erase x).filter fun y => (label A M x y).Nonempty
    have share : W ⊆ R := by
      intro y j
      obtain ⟨k,z,m⟩ := mem_filter.mp j
      obtain ⟨ne,r⟩ := mem_erase.mp k
      obtain ⟨u,e,f⟩ := mem_label.mp m
      exact mem_inter.mpr ⟨r,mem_dual.mpr
        ⟨h.sub r,ne,h.thin.tf (h.marks u) (h.sub i) (h.sub r) e.symm f.symm⟩⟩
    have three : 3 ≤ W.card := h.partners i
    have many := three.trans (card_le_card share)
    have erase : R ⊆ C.erase x := fun _ j =>
      mem_erase.mpr ⟨(mem_dual.mp (mem_inter.mp j).2).2.1,(mem_inter.mp j).1⟩
    have top := card_le_card erase
    rw [card_erase_of_mem i,five] at top
    have count : T.card ≤ 1 + R.card := by
      by_contra! big
      have eq := eq_of_subset_of_card_le sub (by omega)
      rw [eq] at ind
      have keep : C.erase x ⊆ R := by
        intro y j
        obtain ⟨ne,m⟩ := mem_erase.mp j
        exact mem_inter.mpr ⟨m,mem_dual.mpr ⟨h.sub m,ne,ind i m⟩⟩
      have := card_le_card keep
      rw [card_erase_of_mem i,five] at this
      omega
    have outside := sum_le_sum (s := C \ R) fun y j => least y (mem_sdiff.mp j).1
    have rc : R ⊆ C := inter_subset_left
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset rc,five] at outside
    have split := sum_sdiff (f := fun y => (neighborsIn A S y).card) rc
    have order := dual_size (G := A) (h.sub i)
    have size := h.size
    have loss (y) :
        (if y ∈ W then 1 else 0) ≤ (label A S x y).card := by
      split
      next m =>
        obtain ⟨z,u⟩ := (mem_filter.mp m).2
        obtain ⟨k,a,b⟩ := mem_label.mp u
        exact card_pos.mpr ⟨z,mem_label.mpr ⟨h.marks k,a,b⟩⟩
      exact Nat.zero_le _
    have line (y) (j : y ∈ R) :
        8 + (if y ∈ W then 1 else 0) ≤ (neighborsIn A S y).card + (neighborsIn A S x).card ∧
        5 + (if y ∈ W then 1 else 0) ≤ (neighborsIn A S y).card +
          (if (neighborsIn A (dual A S x) y).card = 4 then 1 else 0) := by
      have m := (mem_inter.mp j).2
      have cut : (dual A (dual A S x) y).card < 18 :=
        (edge_bounds 5 (by decide) ((h.thin.away (h.sub i)).away m)).1
      have := degree_split m
      have := dual_size (G := A) m
      have := loss y
      have adj : 5 ≤ (neighborsIn A (dual A S x) y).card +
          (if (neighborsIn A (dual A S x) y).card = 4 then 1 else 0) := by
        split <;> omega
      constructor <;> omega
    have low := sum_le_sum (s := R) fun y j => (line y j).1
    have cost := sum_le_sum (s := R) fun y j => (line y j).2
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
      ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr share] at low
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,← card_filter,
      filter_mem_eq_inter,inter_eq_right.mpr share] at cost
    apply le_trans (show 20 + T.card ≤ 21 + R.card by omega)
    apply arithmetic (r := R.card) (by omega) small split outside
      (le_trans (Nat.add_le_add_left three _) low) (le_trans (Nat.add_le_add_left three _) cost)
    intro dx
    exact few h i (by omega) (Subset.refl R)
  omega

open LinkedRows110

/-- Only the five doubles and the original four marks are singled out.
The restored degree sum on C includes ten incidences to the marks. -/
def Cut (V : Type*) (P : Mark → Mark → ℕ) (a b : Mark) : Prop :=
  ∃ (A : SimpleGraph V) (S C M T : Finset V) (r l u v E w g : ℕ),
    Linked110.Labels A S C M ∧ T ⊆ C ∧ Independent A T ∧
    total P a + total P b + u + v + E + 2*w ≤ P a b + 92 + r + 2*T.card + l + g ∧
    10 ≤ u + v + E + w ∧ g ≤ 1 ∧ r + links A C S + l + T.card ≤ 45

theorem impossible [Fintype V] {G : SimpleGraph Mark} {P : Mark → Mark → ℕ}
    (h : LinkedRows110.Data G P)
    (cuts : ∀ a b, Good G a → Good G b → G.Adj a b → Separation111.Cut V P a b) : False := by
  obtain ⟨a,b,ga,gb,e,low⟩ := h.nine
  obtain ⟨A,S,C,M,T,r,l,u,v,E,w,g,labels,sub,ind,upper,partner,single,balance⟩ :=
    cuts a b ga gb e
  have := degree_sum labels sub ind
  omega

end Erdos151.Separation111
