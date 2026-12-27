import MathProofs.Erdos151.RamseyPocketPairs

/-! Exchange a five-element row for the five other marks on the
same vertex type. Outside the row the edges stay fixed. The mark
inequality on the old graph supplies independence cap eight on the new one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {B : Finset (Fin 34)} {w : Fin 6} {f : Fin 34 → Fin 6} {x y : Fin 34}

theorem name_centers (five : B.card = 5) (w : Fin 6) :
    ∃ f : Fin 34 → Fin 6, B.image f = univ.erase w := by
  have size : (univ.erase w).card = 5 := by
    rw [card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin]
  let e := (equivFinOfCardEq five).trans (equivFinOfCardEq size).symm
  let f (x : Fin 34) := if i : x ∈ B then (e ⟨x,i⟩).val else w
  refine ⟨f,?_⟩
  ext a
  constructor
  · intro i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    simpa only [f,dif_pos j] using (e ⟨x,j⟩).property
  intro i
  obtain ⟨⟨x,j⟩,t⟩ := e.surjective ⟨a,i⟩
  refine mem_image.mpr ⟨x,j,?_⟩
  simpa only [f,dif_pos j] using congrArg Subtype.val t

def exchange (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34))
    (L : Fin 34 → Finset (Fin 6)) (f : Fin 34 → Fin 6) : SimpleGraph (Fin 34) where
  Adj x y := if x ∈ B then y ∉ B ∧ f x ∈ L y
    else if y ∈ B then f y ∈ L x else A.Adj x y
  symm := by
    constructor
    intro x y e
    by_cases i : x ∈ B <;> by_cases j : y ∈ B <;> simp [i,j] at e ⊢
    all_goals first | exact e | exact e.symm
  loopless := by
    constructor
    intro x
    by_cases i : x ∈ B <;> simp [i]

theorem exchange_out (i : x ∉ B) (j : y ∉ B) :
    A.Adj x y ↔ (exchange A B L f).Adj x y := by simp [exchange,i,j]

theorem exchange_center (i : y ∈ B) :
    (exchange A B L f).Adj y x ↔ x ∉ B ∧ f y ∈ L x := by simp [exchange,i]

theorem exchange_ind (A : SimpleGraph (Fin 34)) (B : Finset (Fin 34))
    (L : Fin 34 → Finset (Fin 6)) (f : Fin 34 → Fin 6) :
    Independent (exchange A B L f) B := by
  intro x y i j e
  exact ((exchange_center (A := A) (L := L) (f := f) i).mp e).1 j

theorem Rows.exchange_tf (h : Rows A L) (B : Finset (Fin 34)) (f : Fin 34 → Fin 6) :
    TriangleFreeOn (exchange A B L f) univ := by
  have at_center {a b c} (i : a ∈ B) (ab : (exchange A B L f).Adj a b)
      (ac : (exchange A B L f).Adj a c) (bc : (exchange A B L f).Adj b c) : False := by
    obtain ⟨j,s⟩ := (exchange_center (A := A) (L := L) (f := f) i).mp ab
    obtain ⟨k,t⟩ := (exchange_center (A := A) (L := L) (f := f) i).mp ac
    exact disjoint_left.mp (h.apart b c ((exchange_out (A := A) (L := L) (f := f) j k).mpr bc)) s t
  intro a b c _ _ _ ab ac bc
  by_cases i : a ∈ B
  · exact at_center i ab ac bc
  by_cases j : b ∈ B
  · exact at_center j ab.symm bc ac
  by_cases k : c ∈ B
  · exact at_center k ac.symm bc.symm ab
  exact h.thin.tf (mem_univ a) (mem_univ b) (mem_univ c)
    ((exchange_out (A := A) (L := L) (f := f) i j).mpr ab)
    ((exchange_out (A := A) (L := L) (f := f) i k).mpr ac)
    ((exchange_out (A := A) (L := L) (f := f) j k).mpr bc)

private theorem names_inj (five : B.card = 5) (names : B.image f = univ.erase w) :
    Set.InjOn f ↑B := by
  refine card_image_iff.mp ?_
  rw [names,card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin,five]

/-- Only five marks are available to the outsiders. Every chosen
center takes one more of them away from the independent set. -/
theorem Rows.exchange_thin (h : Rows A L) (five : (row L w).card = 5)
    (names : (row L w).image f = univ.erase w) :
    Thin (exchange A (row L w) L f) univ 8 := by
  refine ⟨h.exchange_tf _ _,?_⟩
  intro I _ free
  let J := I ∩ row L w
  let T := I \ J
  have inc : J ⊆ row L w := inter_subset_right
  have sub : J ⊆ I := inter_subset_left
  have out (x) (i : x ∈ T) : x ∉ row L w :=
    fun j => (mem_sdiff.mp i).2 (mem_inter.mpr ⟨(mem_sdiff.mp i).1,j⟩)
  have cap := h.marks T (fun ⦃x y⦄ i j e => free (mem_sdiff.mp i).1 (mem_sdiff.mp j).1
    ((exchange_out (A := A) (L := L) (f := f) (out x i) (out y j)).mp e))
  have sep : Disjoint (J.image f) (T.biUnion L) := by
    apply disjoint_left.mpr
    intro a i j
    obtain ⟨x,m,rfl⟩ := mem_image.mp i
    obtain ⟨y,n,t⟩ := mem_biUnion.mp j
    exact free (sub m) (mem_sdiff.mp n).1
      ((exchange_center (A := A) (L := L) (f := f) (inc m)).mpr ⟨out y n,t⟩)
  have cover : J.image f ∪ T.biUnion L ⊆ univ.erase w := by
    apply union_subset
    · rw [← names]
      exact image_subset_image inc
    intro a i
    obtain ⟨x,j,t⟩ := mem_biUnion.mp i
    exact mem_erase.mpr ⟨fun e => out x j (mem_filter.mpr ⟨mem_univ _,e ▸ t⟩),mem_univ _⟩
  have count := card_le_card cover
  have inj : Set.InjOn f ↑J := fun _ i _ j => names_inj five names (inc i) (inc j)
  rw [card_union_of_disjoint sep,card_image_of_injOn inj,
    card_erase_of_mem (mem_univ w),card_univ,Fintype.card_fin] at count
  have size : T.card + J.card = I.card := card_sdiff_add_card_eq_card sub
  omega

theorem exchange_labels (five : (row L w).card = 5)
    (names : (row L w).image f = univ.erase w) (i : x ∉ row L w) :
    (neighborsIn (exchange A (row L w) L f) (row L w) x).card = (L x).card := by
  let S := neighborsIn (exchange A (row L w) L f) (row L w) x
  have sub : S ⊆ row L w := filter_subset _ _
  have eq : S.image f = L x := by
    ext a
    constructor
    · intro j
      obtain ⟨y,m,rfl⟩ := mem_image.mp j
      exact ((exchange_center (A := A) (L := L) (f := f) (sub m)).mp (mem_neighbors.mp m).2.symm).2
    intro j
    have m : a ∈ (row L w).image f := by
      rw [names]
      exact mem_erase.mpr ⟨fun e => i (mem_filter.mpr ⟨mem_univ _,e ▸ j⟩),mem_univ _⟩
    obtain ⟨y,t,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨y,mem_neighbors.mpr ⟨t,
      ((exchange_center (A := A) (L := L) (f := f) t).mpr ⟨i,j⟩).symm⟩,rfl⟩
  have inj : Set.InjOn f ↑S := fun _ m _ n => names_inj five names (sub m) (sub n)
  exact (card_image_of_injOn inj).symm.trans (congrArg card eq)

end Erdos151.Frozen
