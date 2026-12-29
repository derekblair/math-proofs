import MathProofs.Erdos151.RamseyPocket91Owners

/-! The doubles give distinct edges on the seven owners. If the owners
of a double were nonadjacent, they and the double could replace two
members of the seven. Compare RamseySix41Shape. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen.Pocket91

variable {A : SimpleGraph (Fin 34)} {D P : Finset (Fin 34)} {x y z : Fin 34}

theorem Tight.three (h : Tight A D P) (i : x ∈ D) (j : y ∈ D) (k : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : ¬ A.Adj x y) (b : ¬ A.Adj x z) (c : ¬ A.Adj y z)
    {R : Finset (Fin 34)} (inc : R ⊆ P)
    (u : neighborsIn A P x ⊆ R) (v : neighborsIn A P y ⊆ R)
    (w : neighborsIn A P z ⊆ R) : 3 ≤ R.card := by
  have ind : Independent A {x,y,z} := by
    apply ((ActiveCuts.one_independent A z).insert_with
      (x := y) (fun t m => by rw [mem_singleton.mp m]; exact c)).insert_with
    intro t m
    rcases mem_insert.mp m with rfl|n
    · exact a
    rw [mem_singleton.mp n]
    exact b
  have sub : ({x,y,z} : Finset (Fin 34)) ⊆ D := insert_subset i (insert_subset j (singleton_subset_iff.mpr k))
  have bound := h.hall sub ind inc (by
    intro t m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact u
    · exact v
    exact w)
  rw [card_insert_of_notMem (show x ∉ ({y,z} : Finset (Fin 34)) by simp [xy,xz]),
    card_pair_eq_two_iff.mpr yz] at bound
  exact bound

theorem Tight.apart (h : Tight A D P) (i : x ∈ D) (j : y ∈ D)
    (inc : neighborsIn A P x ⊆ neighborsIn A P y) : ¬ A.Adj x y := by
  obtain ⟨w,m⟩ := card_pos.mp (h.positive x i)
  exact fun e => h.cap.tf (mem_union_left _ i) (mem_union_left _ j)
    (mem_union_right _ (mem_neighbors.mp m).1) e (mem_neighbors.mp m).2
      (mem_neighbors.mp (inc m)).2

theorem Tight.owner_edge (h : Tight A D P) (k : z ∈ D \ singles A D P) :
    ∃ a ∈ singles A D P, ∃ b ∈ singles A D P, A.Adj a b ∧
      ¬ A.Adj z a ∧ ¬ A.Adj z b ∧
      neighborsIn A P z = neighborsIn A P a ∪ neighborsIn A P b := by
  obtain ⟨i,j⟩ := mem_sdiff.mp k
  have two := h.count.2.2 z k
  obtain ⟨r,s,ne,eq⟩ := card_eq_two.mp two
  obtain ⟨a,ma,ea⟩ := h.owner (w := r) (mem_neighbors.mp (show r ∈ neighborsIn A P z by rw [eq]; simp)).1
  obtain ⟨b,mb,eb⟩ := h.owner (w := s) (mem_neighbors.mp (show s ∈ neighborsIn A P z by rw [eq]; simp)).1
  have ab : a ≠ b := by
    intro same
    rw [same,eb] at ea
    exact ne (mem_singleton.mp (ea.symm.subset (mem_singleton_self _)))
  have both : neighborsIn A P z = neighborsIn A P a ∪ neighborsIn A P b := by
    rw [eq,ea,eb]
    ext
    simp
  have sa : neighborsIn A P a ⊆ neighborsIn A P z := by
    rw [both]
    exact subset_union_left
  have sb : neighborsIn A P b ⊆ neighborsIn A P z := by
    rw [both]
    exact subset_union_right
  have u := (mem_filter.mp ma).1
  have v := (mem_filter.mp mb).1
  have az := h.apart u i sa
  have bz := h.apart v i sb
  refine ⟨a,ma,b,mb,?_,fun e => az e.symm,fun e => bz e.symm,both⟩
  by_contra no
  have := h.three (R := neighborsIn A P z) u v i ab (fun e => j (e ▸ ma)) (fun e => j (e ▸ mb))
    no az bz (filter_subset _ _) sa sb (Subset.refl _)
  omega

theorem Tight.different (h : Tight A D P) (i : x ∈ D \ singles A D P)
    (j : y ∈ D \ singles A D P) (ne : x ≠ y) :
    neighborsIn A P x ≠ neighborsIn A P y := by
  intro same
  obtain ⟨a,m,b,_,_,_,_,eq⟩ := h.owner_edge i
  obtain ⟨u,s⟩ := mem_sdiff.mp i
  obtain ⟨v,t⟩ := mem_sdiff.mp j
  have w := (mem_filter.mp m).1
  have sub : neighborsIn A P a ⊆ neighborsIn A P x := by
    rw [eq]
    exact subset_union_left
  have := h.three (R := neighborsIn A P x) w u v (fun e => s (e ▸ m)) (fun e => t (e ▸ m)) ne
    (h.apart w u sub) (h.apart w v (sub.trans same.subset)) (h.apart u v same.subset)
    (filter_subset _ _) sub (Subset.refl _) same.symm.subset
  have := h.count.2.2 x i
  omega

end Erdos151.Frozen.Pocket91
