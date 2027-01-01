import MathProofs.Erdos151.RamseyOutside

/-! Count private neighbors from the other endpoint of a short row.
The row consists of five independent vertices. Each can be replaced
by at most four of its private neighbors in an independent set. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)}
  {L : Fin 34 → Finset (Fin 6)} {a : Fin 6} {z : Fin 34}

def Frozen.pocket (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) :=
  (univ \ B).filter fun x => neighborsIn A B x = {z}

theorem Frozen.in_pocket {x : Fin 34} (u : x ∈ pocket A B z) :
    x ∉ B ∧ A.Adj x z ∧ ∀ y ∈ B.erase z, ¬ A.Adj x y := by
  obtain ⟨v,e⟩ := mem_filter.mp u
  have t : z ∈ neighborsIn A B x := by rw [e]; exact mem_singleton_self _
  refine ⟨(mem_sdiff.mp v).2,(mem_neighbors.mp t).2,?_⟩
  intro y m r
  have p := mem_neighbors.mpr ⟨(mem_erase.mp m).2,r⟩
  rw [e] at p
  exact (mem_erase.mp m).1 (mem_singleton.mp p)

theorem Frozen.pocket_ind (h : Thin A univ 8) (i : Independent A B) (z) :
    Independent A (pocket A B z ∪ B.erase z) := by
  intro x y u v e
  rcases mem_union.mp u with p|p <;> rcases mem_union.mp v with q|q
  · exact h.tf (mem_univ z) (mem_univ x) (mem_univ y)
      (in_pocket p).2.1.symm (in_pocket q).2.1.symm e
  · exact (in_pocket p).2.2 _ q e
  · exact (in_pocket q).2.2 _ p e.symm
  · exact i (mem_erase.mp p).2 (mem_erase.mp q).2 e

theorem Frozen.pocket_size (m : z ∈ B) (n : B.card = 5) :
    (pocket A B z ∪ B.erase z).card = (pocket A B z).card + 4 := by
  have d : Disjoint (pocket A B z) (B.erase z) :=
    disjoint_left.mpr fun _ p u => (in_pocket p).1 (mem_erase.mp u).2
  rw [card_union_of_disjoint d,card_erase_of_mem m,n]

theorem Frozen.pocket_upper (h : Thin A univ 8) (i : Independent A B) (n : B.card = 5)
    (m : z ∈ B) : (pocket A B z).card ≤ 4 := by
  have c := h.cap _ (subset_univ _) (pocket_ind h i z)
  rw [pocket_size m n] at c
  omega

theorem Frozen.pocket_lower (n : B.card = 5)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) :
    58 ≤ links A B univ + ∑ z ∈ B, (pocket A B z).card := by
  have each (x) (u : x ∈ univ \ B) :
      2 ≤ (neighborsIn A B x).card + ∑ z ∈ B, if neighborsIn A B x = {z} then 1 else 0 := by
    have := card_pos.mpr (cross x (mem_sdiff.mp u).2)
    by_cases one : (neighborsIn A B x).card = 1
    · obtain ⟨z,e⟩ := card_eq_one.mp one
      have m := singleton_subset_iff.mp (e.symm.subset.trans (filter_subset _ _))
      rw [one,e]
      simp [m]
    · omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    n,sum_add_distrib,sum_comm (s := univ \ B) (t := B)] at t
  have up : links A (univ \ B) B ≤ links A B univ :=
    (links_mono (subset_univ _)).trans_eq (links_flip _ _ _)
  simp only [pocket,card_filter]
  exact t.trans (Nat.add_le_add_right up _)

theorem Frozen.Rows.row_ind (h : Rows A L) (a : Fin 6) : Independent A (row L a) :=
  fun _ _ u v e => disjoint_left.mp (h.apart _ _ e) (mem_filter.mp u).2 (mem_filter.mp v).2

theorem Frozen.Rows.short_budget (h : Rows A L) (n : B.card = 5) :
    links A B univ + ∑ z ∈ B, (L z).card ≤ 45 := by
  have t := sum_le_sum (s := B) fun z _ => h.degree z
  rw [sum_add_distrib,sum_const,smul_eq_mul,n] at t
  exact t

theorem Frozen.short_cross {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph 118 130 X)
    (ok : layerTest 9 6 30 117 130 X L = true) (a : Fin 6) (x : Fin 34) (u : x ∉ row L a) :
    (neighborsIn r.graph (row L a) x).Nonempty := by
  have no : a ∉ L x := fun m => u (mem_filter.mpr ⟨mem_univ _,m⟩)
  obtain ⟨z,m,v⟩ := (conditions (saturated_relax r ok)).2.2.2.1 x a no
  exact ⟨z,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,m⟩⟩


theorem Frozen.Rows.opposite_five (h : Rows A L) (n : (row L a).card = 5)
    (cross : ∀ x, x ∉ row L a → (neighborsIn A (row L a) x).Nonempty) :
    38 ≤ links A (row L a) univ ∧ (∑ z ∈ row L a, (L z).card) ≤ 7 ∧
    ∀ z ∈ row L a, (L z).card ≤ 2 := by
  have ind := h.row_ind a
  have upper (x) (m : x ∈ (row L a)) := pocket_upper h.thin ind n m
  have u := sum_le_sum upper
  rw [sum_const,smul_eq_mul,n] at u
  have lo := pocket_lower n cross
  have budget := h.short_budget n
  have room : (∑ z ∈ (row L a), (L z).card) ≤ 7 := by omega
  refine ⟨by omega,room,?_⟩
  intro z m
  by_contra! big
  have four : ((row L a).erase z).card = 4 := by rw [card_erase_of_mem m,n]
  have pos (y) (v : y ∈ (row L a).erase z) : 1 ≤ (L y).card :=
    card_pos.mpr ⟨a,(mem_filter.mp (mem_erase.mp v).2).2⟩
  have t := sum_le_sum pos
  rw [sum_const,smul_eq_mul,four] at t
  rw [← add_sum_erase _ _ m] at room
  have exact_one (y) (v : y ∈ (row L a).erase z) : L y = {a} := by
    have le : (L y).card ≤ 1 := by
      by_contra! high
      have c := sum_lt_sum pos ⟨y,v,high⟩
      rw [sum_const,smul_eq_mul,four] at c
      omega
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp (mem_erase.mp v).2).2)
      (by rw [card_singleton]; exact le)).symm
  have full : (pocket A (row L a) z).card = 4 := by
    by_contra ne
    have c := sum_lt_sum upper ⟨z,m,lt_of_le_of_ne (upper z m) ne⟩
    rw [sum_const,smul_eq_mul,n] at c
    rw [← add_sum_erase _ _ m] at budget
    omega
  have sub : (pocket A (row L a) z ∪ (row L a).erase z).biUnion L ⊆ insert a (univ \ L z) := by
    intro b e
    obtain ⟨x,i,j⟩ := mem_biUnion.mp e
    rcases mem_union.mp i with p|p
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,
        disjoint_left.mp (h.apart _ _ (in_pocket p).2.1) j⟩)
    · rw [exact_one x p] at j
      exact mem_insert.mpr (.inl (mem_singleton.mp j))
  have y := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at y
  have c := h.marks _ (pocket_ind h.thin ind z)
  rw [pocket_size m n,full] at c
  omega

end Erdos151
