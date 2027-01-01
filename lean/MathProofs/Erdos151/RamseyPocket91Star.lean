import MathProofs.Erdos151.RamseyPocket91Edges

/-! If a label meets six outsiders, the five doubles using it
give a star at its owner. Exactly one other owner is off this star. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.Pocket91

variable {A : SimpleGraph (Fin 34)} {D P U V : Finset (Fin 34)} {x z w v : Fin 34}

def doubles (A : SimpleGraph (Fin 34)) (D P : Finset (Fin 34)) := D \ singles A D P

theorem Tight.charge (h : Tight A D P) (sub : U ⊆ doubles A D P)
    (f : Fin 34 → Finset (Fin 34))
    (hit : ∀ y ∈ U, ∃ a ∈ V, neighborsIn A P y = f a) : U.card ≤ V.card := by
  have inj : Set.InjOn (neighborsIn A P) ↑U := by
    intro y i t j eq
    exact Classical.byContradiction fun ne => h.different (sub i) (sub j) ne eq
  have cover : U.image (neighborsIn A P) ⊆ V.image f := by
    intro s m
    obtain ⟨y,i,rfl⟩ := mem_image.mp m
    obtain ⟨a,j,eq⟩ := hit y i
    exact mem_image.mpr ⟨a,j,eq.symm⟩
  rw [← card_image_of_injOn inj]
  exact (card_le_card cover).trans card_image_le

structure Star (A : SimpleGraph (Fin 34)) (D P : Finset (Fin 34)) (x z w : Fin 34) : Prop where
  center : z ∈ singles A D P
  label : neighborsIn A P z = {x}
  last : w ∈ singles A D P
  off : w ∉ insert z (neighborsIn A D z)
  remaining : singles A D P \ insert z (neighborsIn A D z) = {w}
  five : (neighborsIn A (doubles A D P) x).card = 5
  leaves : ∀ a ∈ neighborsIn A D z, a ∈ singles A D P ∧
    ∃ y ∈ neighborsIn A (doubles A D P) x, neighborsIn A P y = insert x (neighborsIn A P a)

theorem Tight.star (h : Tight A D P) (i : x ∈ P) (six : (neighborsIn A D x).card = 6) :
    ∃ z w, Star A D P x z w := by
  let S := singles A D P
  let T := doubles A D P
  let Y := neighborsIn A T x
  have sub : S ⊆ D := filter_subset _ _
  have part : T ∪ S = D := sdiff_union_of_subset sub
  have sep : Disjoint T S := sdiff_disjoint
  have total := links_split (G := A) (U := {x}) sep
  simp only [part,links,sum_singleton,six,
    show (neighborsIn A S x).card = 1 from h.count.2.1 x i] at total
  have five : Y.card = 5 := by unfold Y; omega
  obtain ⟨z,j,eq⟩ := h.owner i
  let L := (neighborsIn A D z).filter fun a => a ∈ S ∧
    ∃ y ∈ Y, neighborsIn A P y = insert x (neighborsIn A P a)
  have join (r : Finset (Fin 34)) : ({x} : Finset (Fin 34)) ∪ r = insert x r := by
    ext
    simp only [mem_union,mem_singleton,mem_insert]
  have charge : Y.card ≤ L.card := by
    apply h.charge (show Y ⊆ T from filter_subset _ _) (fun a => insert x (neighborsIn A P a))
    intro y m
    obtain ⟨d,e⟩ := mem_neighbors.mp m
    obtain ⟨a,u,b,t,ab,_,_,same⟩ := h.owner_edge d
    have unique (r) (k : r ∈ S) (v : x ∈ neighborsIn A P r) : r = z := by
      have hit : x ∈ neighborsIn A P z := by rw [eq]; exact mem_singleton_self _
      exact card_le_one_iff.mp (h.owner_bound x i)
        (mem_neighbors.mpr ⟨k,(mem_neighbors.mp v).2.symm⟩)
        (mem_neighbors.mpr ⟨j,(mem_neighbors.mp hit).2.symm⟩)
    have hit : x ∈ neighborsIn A P y := mem_neighbors.mpr ⟨i,e.symm⟩
    rw [same] at hit
    rcases mem_union.mp hit with r|r
    · have az := unique a u r
      subst a
      rw [eq,join] at same
      exact ⟨b,mem_filter.mpr ⟨mem_neighbors.mpr ⟨sub t,ab⟩,t,y,m,same⟩,same⟩
    have bz := unique b t r
    subst b
    rw [eq,union_comm,join] at same
    exact ⟨a,mem_filter.mpr ⟨mem_neighbors.mpr ⟨sub u,ab.symm⟩,u,y,m,same⟩,same⟩
  have lim := h.limit j
  have inc : L ⊆ neighborsIn A D z := filter_subset _ _
  have count := card_le_card inc
  have all := eq_of_subset_of_card_le inc (by omega)
  have leaves (a) (m : a ∈ neighborsIn A D z) := (mem_filter.mp (show a ∈ L by rwa [all])).2
  have tree : insert z (neighborsIn A D z) ⊆ S := insert_subset j (fun a m => (leaves a m).1)
  have out : z ∉ neighborsIn A D z := fun m => (mem_neighbors.mp m).2.ne rfl
  have one : (S \ insert z (neighborsIn A D z)).card = 1 := by
    rw [card_sdiff_of_subset tree,card_insert_of_notMem out,show S.card = 7 from h.count.1]
    omega
  obtain ⟨w,last⟩ := card_eq_one.mp one
  have m : w ∈ S \ insert z (neighborsIn A D z) := by rw [last]; exact mem_singleton_self _
  exact ⟨z,w,j,eq,(mem_sdiff.mp m).1,(mem_sdiff.mp m).2,last,five,leaves⟩

def rest (A : SimpleGraph (Fin 34)) (D P : Finset (Fin 34)) (x : Fin 34) :=
  doubles A D P \ neighborsIn A (doubles A D P) x

/-- The other three doubles avoid the center. Their edges cannot have
both ends among the leaves, so all three use the last owner. -/
theorem Tight.remaining (h : Tight A D P) (s : Star A D P x z w)
    (m : v ∈ rest A D P x) :
    ∃ a ∈ neighborsIn A D z, A.Adj w a ∧ neighborsIn A P v = neighborsIn A P w ∪ neighborsIn A P a := by
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  have no : x ∉ neighborsIn A P v := fun k =>
    j (mem_neighbors.mpr ⟨i,(mem_neighbors.mp k).2.symm⟩)
  obtain ⟨a,u,b,t,ab,_,_,eq⟩ := h.owner_edge i
  have either (a) (r : a ∈ singles A D P) (inc : neighborsIn A P a ⊆ neighborsIn A P v) :
      a ∈ neighborsIn A D z ∨ a = w := by
    by_cases yes : a ∈ neighborsIn A D z
    · exact .inl yes
    have ne : a ≠ z := by
      rintro rfl
      exact no (inc (by rw [s.label]; exact mem_singleton_self _))
    have k : a ∈ singles A D P \ insert z (neighborsIn A D z) :=
      mem_sdiff.mpr ⟨r,fun p => (mem_insert.mp p).elim ne yes⟩
    rw [s.remaining] at k
    exact .inr (mem_singleton.mp k)
  rcases either a u (by rw [eq]; exact subset_union_left) with ma|ma <;>
    rcases either b t (by rw [eq]; exact subset_union_right) with mb|mb
  · exact (h.cap.tf (mem_union_left _ (mem_filter.mp s.center).1)
      (mem_union_left _ (mem_filter.mp u).1) (mem_union_left _ (mem_filter.mp t).1)
      (mem_neighbors.mp ma).2 (mem_neighbors.mp mb).2 ab).elim
  · subst b
    exact ⟨a,ma,ab.symm,eq.trans (union_comm _ _)⟩
  · subst a
    exact ⟨b,mb,ab,eq⟩
  exact (ab.ne (ma.trans mb.symm)).elim

end Erdos151.Frozen.Pocket91
