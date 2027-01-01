import MathProofs.Erdos151.RamseyFive129Limits

/-! Number the five blanks along their two disjoint edges, leaving
the isolated vertex last. Deleting one vertex leaves at least one edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

@[reducible] def paired (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

structure Frame (A : SimpleGraph Point) (D : Finset Point) where
  f : Fin 5 → Point
  inj : Function.Injective f
  image : univ.image f = D
  edge : ∀ i j, A.Adj (f i) (f j) ↔ paired i j

variable {A : SimpleGraph Point} {D : Finset Point}

private theorem find_edge (h : Thin A D 3) (many : 4 ≤ D.card) :
    ∃ a ∈ D, ∃ b ∈ D, A.Adj a b := by
  by_contra! no
  have ind : Independent A D := fun {x y} i j => no x i y j
  have := h.cap D (Subset.refl D) ind
  omega

private theorem frame_edges (f : Fin 5 → Point) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ D) (deg : ∀ x ∈ D, (neighborsIn A D x).card ≤ 1)
    (ab : A.Adj (f 0) (f 1)) (cd : A.Adj (f 2) (f 3)) :
    ∀ i j, A.Adj (f i) (f j) ↔ paired i j := by
  have unique (i j k : Fin 5) (e : A.Adj (f i) (f j)) (g : A.Adj (f i) (f k)) :
      j = k := inj (card_le_one_iff.mp (deg _ (mem i))
        (mem_neighbors.mpr ⟨mem j,e⟩) (mem_neighbors.mpr ⟨mem k,g⟩))
  have cases5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  intro i j
  unfold paired
  constructor
  · intro e
    rcases cases5 i with rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨rfl,unique 0 j 1 e ab⟩
    · exact .inr (.inl ⟨rfl,unique 1 j 0 e ab.symm⟩)
    · exact .inr (.inr (.inl ⟨rfl,unique 2 j 3 e cd⟩))
    · exact .inr (.inr (.inr ⟨rfl,unique 3 j 2 e cd.symm⟩))
    exfalso
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl
    · exact (by decide : (4 : Fin 5) ≠ 1) (unique 0 4 1 e.symm ab)
    · exact (by decide : (4 : Fin 5) ≠ 0) (unique 1 4 0 e.symm ab.symm)
    · exact (by decide : (4 : Fin 5) ≠ 3) (unique 2 4 3 e.symm cd)
    · exact (by decide : (4 : Fin 5) ≠ 2) (unique 3 4 2 e.symm cd.symm)
    exact e.ne rfl
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ab
  · exact ab.symm
  · exact cd
  exact cd.symm

theorem frame (h : Thin A D 3) (five : D.card = 5) (four : mass A D = 4) :
    Nonempty (Frame A D) := by
  have deg (x) (i : x ∈ D) : (neighborsIn A D x).card ≤ 1 := by
    have cut := mass_erase A i
    have same : @Finset.erase Point (fun a b => Classical.propDecidable (a = b))
        D x = D.erase x := by ext; simp only [mem_erase]
    rw [same] at cut
    have low := (edge_bounds 3 (by decide) (h.restrict (erase_subset x _))).2
    rw [card_erase_of_mem i,five] at low
    change 2 ≤ mass A (D.erase x) at low
    omega
  obtain ⟨a,ma,b,mb,ab⟩ := find_edge h (by omega)
  obtain ⟨c,mc,d,md,cd⟩ := find_edge (h.restrict (erase_subset a D))
    (le_of_eq (by rw [card_erase_of_mem ma,five]))
  obtain ⟨ca,ic⟩ := mem_erase.mp mc
  obtain ⟨da,id'⟩ := mem_erase.mp md
  have cb : c ≠ b := by
    intro eq
    exact da (card_le_one_iff.mp (deg b mb) (mem_neighbors.mpr ⟨id',eq ▸ cd⟩)
      (mem_neighbors.mpr ⟨ma,ab.symm⟩))
  have db : d ≠ b := by
    intro eq
    exact ca (card_le_one_iff.mp (deg b mb) (mem_neighbors.mpr ⟨ic,eq ▸ cd.symm⟩)
      (mem_neighbors.mpr ⟨ma,ab.symm⟩))
  let T : Finset Point := {a,b,c,d}
  have size : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (show a ∉ ({b,c,d} : Finset Point) by simp [ab.ne,ca.symm,da.symm]),
      card_insert_of_notMem (show b ∉ ({c,d} : Finset Point) by simp [cb.symm,db.symm]),
      card_pair_eq_two_iff.mpr cd.ne]
  obtain ⟨e,me,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < D.card by omega)
  have sub : T ⊆ D := insert_subset ma (insert_subset mb
    (insert_subset ic (singleton_subset_iff.mpr id')))
  have cover : insert e T = D := eq_of_subset_of_card_le (insert_subset me sub)
    (le_of_eq (by rw [card_insert_of_notMem out,size,five]))
  let f : Fin 5 → Point := ![a,b,c,d,e]
  have into : D ⊆ univ.image f := by
    rw [← cover]
    unfold T
    refine insert_subset (mem_image.mpr ⟨4,mem_univ _,rfl⟩) ?_
    refine insert_subset (mem_image.mpr ⟨0,mem_univ _,rfl⟩) ?_
    refine insert_subset (mem_image.mpr ⟨1,mem_univ _,rfl⟩) ?_
    refine insert_subset (mem_image.mpr ⟨2,mem_univ _,rfl⟩) ?_
    exact singleton_subset_iff.mpr (mem_image.mpr ⟨3,mem_univ _,rfl⟩)
  have image : univ.image f = D := (eq_of_subset_of_card_le into
    (card_image_le.trans (le_of_eq (by rw [card_univ,Fintype.card_fin,five])))).symm
  have inj : Function.Injective f := by
    have onU : Set.InjOn f ↑(univ : Finset (Fin 5)) :=
      card_image_iff.mp (by rw [image,five,card_univ,Fintype.card_fin])
    exact fun i j => onU (mem_univ i) (mem_univ j)
  have mem (i) : f i ∈ D := image ▸ mem_image_of_mem f (mem_univ i)
  exact ⟨⟨f,inj,image,frame_edges f inj mem deg ab cd⟩⟩

end Erdos151.MarkSums.FullSide
