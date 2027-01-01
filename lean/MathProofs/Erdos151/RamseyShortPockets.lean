import MathProofs.Erdos151.RamseyFloorLift

/-! Delete a member of the independent dominating five-set. The
other four still dominate. Counting private neighbors in this cut
forces degree at least seven, with equality rigid at all four rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z y : Fin 34}

/-- Count single contacts in a subset of the outsiders, even when
some members of B have been removed. -/
private theorem single_contacts {D T : Finset (Fin 34)} (out : T ⊆ univ \ B)
    (same : ∀ x ∈ T, neighborsIn A D x = neighborsIn A B x)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) :
    T.card * 2 ≤ links A T D + ∑ w ∈ D, (pocket A B w).card := by
  have each (x) (u : x ∈ T) :
      2 ≤ (neighborsIn A D x).card + ∑ w ∈ D, if neighborsIn A B x = {w} then 1 else 0 := by
    have pos := card_pos.mpr (cross x (mem_sdiff.mp (out u)).2)
    rw [← same x u] at pos ⊢
    by_cases one : (neighborsIn A D x).card = 1
    · obtain ⟨w,e⟩ := card_eq_one.mp one
      have m := singleton_subset_iff.mp (e.symm.subset.trans (filter_subset _ _))
      rw [one,e]
      simp [m]
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm (s := T) (t := D)] at total
  refine total.trans (Nat.add_le_add_left ?_ _)
  apply sum_le_sum
  intro w _
  rw [← card_filter]
  exact card_le_card (filter_subset_filter _ out)

def SevenCut (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) (z : Fin 34) : Prop :=
  (neighborsIn A univ z).card = 7 ∧ (dual A univ z).card = 26 ∧
    ∀ y ∈ B.erase z, (neighborsIn A (dual A univ z) y).card = 7 ∧
      (pocket A B y).card = 4

theorem short_degree (h : Thin A univ 8) (ind : Independent A B) (five : B.card = 5)
    (cross : ∀ x, x ∉ B → (neighborsIn A B x).Nonempty) (m : z ∈ B) :
    7 ≤ (neighborsIn A univ z).card ∧
      ((neighborsIn A univ z).card = 7 → SevenCut A B z) := by
  let S := dual A univ z
  let D := B.erase z
  have four : D.card = 4 := by unfold D; rw [card_erase_of_mem m,five]
  have sub : D ⊆ S := by
    intro y i
    obtain ⟨ne,t⟩ := mem_erase.mp i
    exact mem_dual.mpr ⟨mem_univ _,ne,ind m t⟩
  have out : S \ D ⊆ univ \ B := by
    intro x u
    obtain ⟨v,w⟩ := mem_sdiff.mp u
    exact mem_sdiff.mpr ⟨mem_univ _,fun b => w (mem_erase.mpr ⟨(mem_dual.mp v).2.1,b⟩)⟩
  have same (x) (u : x ∈ S \ D) : neighborsIn A D x = neighborsIn A B x := by
    have no := (mem_dual.mp (mem_sdiff.mp u).1).2.2
    apply Subset.antisymm (filter_subset_filter _ (erase_subset _ _))
    intro y i
    obtain ⟨b,e⟩ := mem_neighbors.mp i
    exact mem_neighbors.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact no e.symm,b⟩,e⟩
  have lo := single_contacts out same cross
  rw [card_sdiff_of_subset sub,four] at lo
  have inc : links A (S \ D) D ≤ links A D S :=
    (links_mono sdiff_subset).trans_eq (links_flip _ _ _)
  have deg (y) (i : y ∈ D) : (neighborsIn A S y).card ≤ 7 :=
    (h.away (mem_univ z)).deg (sub i)
  have priv (y) (i : y ∈ D) := pocket_upper h ind five (mem_erase.mp i).2
  have a := sum_le_sum deg
  have b := sum_le_sum priv
  rw [sum_const,smul_eq_mul,four] at a b
  have size : S.card + (neighborsIn A univ z).card + 1 = 34 := by
    simpa only [card_univ,Fintype.card_fin] using dual_size (G := A) (mem_univ z)
  unfold links at inc lo
  refine ⟨by omega,fun eq => ⟨eq,by change S.card = 26; omega,?_⟩⟩
  intro y i
  constructor
  · by_contra ne
    have c := sum_lt_sum deg ⟨y,i,lt_of_le_of_ne (deg y i) ne⟩
    rw [sum_const,smul_eq_mul,four] at c
    omega
  by_contra ne
  have c := sum_lt_sum priv ⟨y,i,lt_of_le_of_ne (priv y i) ne⟩
  rw [sum_const,smul_eq_mul,four] at c
  omega

/-- Two degree-seven members retain their degrees after either deletion.
The two neighborhoods and B leave just fifteen other vertices. -/
theorem two_seven_cuts (h : Thin A univ 8) (ind : Independent A B) (five : B.card = 5)
    (eq : links A B univ = 38) (m : z ∈ B) (i : y ∈ B.erase z)
    (a : SevenCut A B z) (b : SevenCut A B y) :
    mass A (dual A univ z) + mass A (dual A univ y) ≤ 316 := by
  have j := (mem_erase.mp i).2
  have t : y ∈ dual A univ z :=
    mem_dual.mpr ⟨mem_univ _,(mem_erase.mp i).1,ind m j⟩
  have empty : label A univ z y = ∅ := by
    have := degree_split t
    have := (a.2.2 y i).1
    have := b.1
    exact card_eq_zero.mp (by omega)
  let U := neighborsIn A univ z
  let V := neighborsIn A univ y
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro x p q
    have r : x ∈ label A univ z y :=
      mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp p).2,(mem_neighbors.mp q).2⟩
    rw [empty] at r
    exact notMem_empty _ r
  have sep : Disjoint B (U ∪ V) := by
    apply disjoint_left.mpr
    intro x p q
    rcases mem_union.mp q with k|k
    · exact ind m p (mem_neighbors.mp k).2
    exact ind j p (mem_neighbors.mp k).2
  let C := B ∪ (U ∪ V)
  have size : C.card = 19 := by
    unfold C
    rw [card_union_of_disjoint sep,card_union_of_disjoint dis,five]
    exact congrArg₂ (fun r s : ℕ => 5 + (r+s)) a.1 b.1
  have cap := sum_le_sum (s := univ \ C) fun x _ => h.deg (mem_univ x)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,size] at cap
  have count : links A (univ \ C) univ + links A C univ = mass A univ :=
    sum_sdiff (f := fun x => (neighborsIn A univ x).card) (subset_univ C)
  unfold C at count
  rw [links_add sep,links_add dis,eq] at count
  change links A (univ \ C) univ ≤ _ at cap
  change links A (univ \ C) univ + (38 + (rowsum A univ z + rowsum A univ y)) =
    mass A univ at count
  have u := h.mass_split (mem_univ z)
  have v := h.mass_split (mem_univ y)
  omega

variable {L : Fin 34 → Finset (Fin 6)} {w : Fin 6}

def ShortShape (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34)) : Prop :=
  links A B univ ≤ 39 ∧
  (∀ x ∈ B, 7 ≤ (neighborsIn A univ x).card) ∧
  (∃ x ∈ B, SevenCut A B x) ∧
  (links A B univ = 38 → ∃ x ∈ B, SevenCut A B x ∧ mass A (dual A univ x) ≤ 158)

theorem Rows.short_shape (h : Rows A L) (five : (row L w).card = 5)
    (cross : ∀ x, x ∉ row L w → (neighborsIn A (row L w) x).Nonempty) :
    ShortShape A (row L w) := by
  let B := row L w
  have ind := h.row_ind w
  have member : ∃ x ∈ B, 2 ≤ (L x).card := by
    by_contra! few
    have sub : B ⊆ group L w := by
      intro x i
      have one : {w} ⊆ L x := singleton_subset_iff.mpr (mem_filter.mp i).2
      exact mem_filter.mpr ⟨mem_univ _,(eq_of_subset_of_card_le one
        (by rw [card_singleton]; exact Nat.le_of_lt_succ (few x i))).symm⟩
    have le := (card_le_card sub).trans (h.private_cap w)
    change (row L w).card ≤ 4 at le
    omega
  obtain ⟨x,i,big⟩ := member
  have all (y) (j : y ∈ B) := short_degree h.thin ind five cross j
  have seven : (neighborsIn A univ x).card = 7 := by
    have := h.degree x
    have := (all x i).1
    omega
  have first := (all x i).2 seven
  have split : (neighborsIn A univ x).card + links A (B.erase x) univ = links A B univ :=
    add_sum_erase B (fun y => (neighborsIn A univ y).card) i
  have four : (B.erase x).card = 4 := by rw [card_erase_of_mem i]; exact congrArg (· - 1) five
  have upper := sum_le_sum (s := B.erase x) fun y _ => h.thin.deg (mem_univ y)
  rw [sum_const,smul_eq_mul,four] at upper
  change links A (B.erase x) univ ≤ _ at upper
  change ShortShape A B
  refine ⟨by omega,fun y j => (all y j).1,⟨x,i,first⟩,?_⟩
  intro eq
  have another : ∃ y ∈ B.erase x, (neighborsIn A univ y).card = 7 := by
    by_contra! no
    have each (y) (j : y ∈ B.erase x) : 8 ≤ (neighborsIn A univ y).card := by
      have := (all y (mem_erase.mp j).2).1
      have := no y j
      omega
    have lower := sum_le_sum each
    rw [sum_const,smul_eq_mul,four] at lower
    change _ ≤ links A (B.erase x) univ at lower
    omega
  obtain ⟨y,j,d⟩ := another
  have k := (mem_erase.mp j).2
  have second := (all y k).2 d
  have := two_seven_cuts h.thin ind five eq i j first second
  by_cases small : mass A (dual A univ x) ≤ 158
  · exact ⟨x,i,first,small⟩
  exact ⟨y,k,second,by omega⟩

end Erdos151.Frozen
