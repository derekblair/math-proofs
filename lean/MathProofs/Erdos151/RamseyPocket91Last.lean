import MathProofs.Erdos151.RamseyPocket91Star

/-! The last owner must also see the three doubles corresponding
to the leaves it meets. Otherwise four independent outsiders could
replace three members of the seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.Pocket91

variable {A : SimpleGraph (Fin 34)} {D P : Finset (Fin 34)} {x z w v a y : Fin 34}

/-- With leaf label b, the four labels are x, p, xb, pb.
Their only possible edge joins the owner of p to the double xb. -/
theorem Tight.cross (h : Tight A D P) (s : Star A D P x z w)
    (m : v ∈ rest A D P x) (i : a ∈ neighborsIn A D z)
    (eq : neighborsIn A P v = neighborsIn A P w ∪ neighborsIn A P a)
    (j : y ∈ neighborsIn A (doubles A D P) x)
    (ey : neighborsIn A P y = insert x (neighborsIn A P a)) : A.Adj w y := by
  have mz := (mem_filter.mp s.center).1
  have mw := (mem_filter.mp s.last).1
  obtain ⟨mv,nv⟩ := mem_sdiff.mp m
  obtain ⟨my,_⟩ := mem_neighbors.mp j
  obtain ⟨dv,sv⟩ := mem_sdiff.mp mv
  obtain ⟨dy,sy⟩ := mem_sdiff.mp my
  have zw : z ≠ w := fun e => s.off (mem_insert.mpr (.inl e.symm))
  have zv : z ≠ v := fun e => sv (e ▸ s.center)
  have zy : z ≠ y := fun e => sy (e ▸ s.center)
  have wv : w ≠ v := fun e => sv (e ▸ s.last)
  have wy : w ≠ y := fun e => sy (e ▸ s.last)
  have vy : v ≠ y := fun e => nv (e.symm ▸ j)
  have az : ¬ A.Adj z w := fun e => s.off (mem_insert.mpr (.inr (mem_neighbors.mpr ⟨mw,e⟩)))
  have av : ¬ A.Adj z v := fun e => sv (s.leaves v (mem_neighbors.mpr ⟨dv,e⟩)).1
  have ay := h.apart mz dy (by rw [s.label,ey]; exact singleton_subset_iff.mpr (mem_insert_self _ _))
  have bw := h.apart mw dv (by rw [eq]; exact subset_union_left)
  have byv : ¬ A.Adj v y := by
    obtain ⟨t,k⟩ := card_pos.mp (h.positive a (mem_neighbors.mp i).1)
    have left : t ∈ neighborsIn A P v := by rw [eq]; exact mem_union_right _ k
    have right : t ∈ neighborsIn A P y := by rw [ey]; exact mem_insert_of_mem k
    exact h.cap.tf (mem_union_right _ (mem_neighbors.mp k).1) (mem_union_left _ dv)
      (mem_union_left _ dy) (mem_neighbors.mp left).2.symm (mem_neighbors.mp right).2.symm
  by_contra no
  have ind : Independent A {z,w,v,y} := by
    have pair := (ActiveCuts.one_independent A y).insert_with
      (x := v) (fun t k => by rw [mem_singleton.mp k]; exact byv)
    have triple : Independent A {w,v,y} := by
      apply pair.insert_with
      intro t k
      rcases mem_insert.mp k with rfl|r
      · exact bw
      rw [mem_singleton.mp r]
      exact no
    apply triple.insert_with
    intro t k
    simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · exact az
    · exact av
    exact ay
  have sub : ({z,w,v,y} : Finset (Fin 34)) ⊆ D :=
    insert_subset mz (insert_subset mw (insert_subset dv (singleton_subset_iff.mpr dy)))
  have inP : x ∈ P := (mem_neighbors.mp
    (show x ∈ neighborsIn A P z by rw [s.label]; exact mem_singleton_self _)).1
  have bound := h.hall sub ind (insert_subset inP (show neighborsIn A P v ⊆ P from filter_subset _ _))
    (by
      intro t k
      simp only [mem_insert,mem_singleton] at k
      rcases k with rfl|rfl|rfl|rfl
      · rw [s.label]; exact singleton_subset_iff.mpr (mem_insert_self _ _)
      · rw [eq]; exact fun _ k => mem_insert_of_mem (mem_union_left _ k)
      · exact subset_insert _ _
      rw [ey,eq]
      exact insert_subset (mem_insert_self _ _) (fun _ k => mem_insert_of_mem (mem_union_right _ k)))
  rw [card_insert_of_notMem (show z ∉ ({w,v,y} : Finset (Fin 34)) by simp [zw,zv,zy]),
    card_insert_of_notMem (show w ∉ ({v,y} : Finset (Fin 34)) by simp [wv,wy]),
    card_pair_eq_two_iff.mpr vy] at bound
  have := card_insert_le x (neighborsIn A P v)
  have := h.count.2.2 v mv
  omega

theorem Tight.no_star (h : Tight A D P) (s : Star A D P x z w) : False := by
  let S := singles A D P
  let T := doubles A D P
  let R := rest A D P x
  have size : R.card = 3 := by
    unfold R rest
    rw [card_sdiff_of_subset (show neighborsIn A (doubles A D P) x ⊆ doubles A D P
      from filter_subset _ _),s.five]
    unfold doubles
    rw [card_sdiff_of_subset (show singles A D P ⊆ D from filter_subset _ _),h.count.1,h.fifteen]
  have inc : R ⊆ T := sdiff_subset
  have old : R.card ≤ (neighborsIn A S w).card := by
    apply h.charge inc (fun a => neighborsIn A P w ∪ neighborsIn A P a)
    intro v m
    obtain ⟨a,i,e,eq⟩ := h.remaining s m
    exact ⟨a,mem_neighbors.mpr ⟨(s.leaves a i).1,e⟩,eq⟩
  have new : R.card ≤ (neighborsIn A T w).card := by
    apply h.charge inc (fun y => neighborsIn A P w ∪ (neighborsIn A P y).erase x)
    intro v m
    obtain ⟨a,i,_,eq⟩ := h.remaining s m
    obtain ⟨_,y,j,ey⟩ := s.leaves a i
    have no : x ∉ neighborsIn A P a := by
      intro k
      have hit : x ∈ neighborsIn A P v := by rw [eq]; exact mem_union_right _ k
      exact (mem_sdiff.mp m).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp m).1,(mem_neighbors.mp hit).2.symm⟩)
    refine ⟨y,mem_neighbors.mpr ⟨(mem_neighbors.mp j).1,h.cross s m i eq j ey⟩,?_⟩
    have erase : (insert x (neighborsIn A P a)).erase x = neighborsIn A P a := by
      ext t
      rw [mem_erase,mem_insert]
      exact ⟨fun p => p.2.resolve_left p.1,
        fun k => ⟨fun e => no (e ▸ k),.inr k⟩⟩
    rw [eq,ey,erase]
  have part : T ∪ S = D := sdiff_union_of_subset (filter_subset _ _)
  have split := links_split (G := A) (U := {w}) (show Disjoint T S from sdiff_disjoint)
  simp only [part,links,sum_singleton] at split
  have := h.limit s.last
  omega

/-- At 23 contacts, every member of the independent seven sees
at most five of the other fifteen outsiders. -/
theorem Tight.not_six (h : Tight A D P) (i : x ∈ P) (six : (neighborsIn A D x).card = 6) :
    False := by
  obtain ⟨z,w,s⟩ := h.star i six
  exact h.no_star s

end Erdos151.Frozen.Pocket91
