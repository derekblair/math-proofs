import MathProofs.Erdos151.RamseySix41Owners

/-! Each blank with two contacts determines an edge on the four
blanks with a single contact. The two edges must be different. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut

variable {A : SimpleGraph Point} {D P : Finset Point} {x y z : Point}

theorem Full.three (h : Full A D P) (i : x ∈ D) (j : y ∈ D) (k : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : ¬ A.Adj x y) (b : ¬ A.Adj x z) (c : ¬ A.Adj y z)
    {R : Finset Point} (inc : R ⊆ P)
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
  have sub : ({x,y,z} : Finset Point) ⊆ D := insert_subset i (pair_inside j k)
  have bound := h.hall sub ind inc (by
    intro t m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact u
    · exact v
    exact w)
  rw [card_insert_of_notMem (show x ∉ ({y,z} : Finset Point) by simp [xy,xz]),
    card_pair_eq_two_iff.mpr yz] at bound
  exact bound

theorem Full.apart (h : Full A D P) (i : x ∈ D) (j : y ∈ D)
    (inc : neighborsIn A P x ⊆ neighborsIn A P y) : ¬ A.Adj x y := by
  obtain ⟨w,m⟩ := card_pos.mp (h.positive x i)
  exact fun e => h.cap.tf (mem_union_left _ i) (mem_union_left _ j)
    (mem_union_right _ (mem_neighbors.mp m).1) e (mem_neighbors.mp m).2
      (mem_neighbors.mp (inc m)).2

theorem Full.owner_edge (h : Full A D P) (k : z ∈ D \ singles A D P) :
    ∃ a ∈ singles A D P, ∃ b ∈ singles A D P, A.Adj a b ∧
      ¬ A.Adj z a ∧ ¬ A.Adj z b ∧
      neighborsIn A P z = neighborsIn A P a ∪ neighborsIn A P b := by
  obtain ⟨i,j⟩ := mem_sdiff.mp k
  have two := h.count.2.2 z k
  obtain ⟨r,s,ne,eq⟩ := card_eq_two.mp two
  have owner (w) (m : w ∈ neighborsIn A P z) :
      ∃ v ∈ singles A D P, neighborsIn A P v = {w} := by
    have t := (mem_neighbors.mp m).1
    obtain ⟨v,n⟩ := card_pos.mp (show 0 < (neighborsIn A (singles A D P) w).card by
      rw [h.count.2.1 w t]; decide)
    obtain ⟨l,e⟩ := mem_neighbors.mp n
    have one : (neighborsIn A P v).card = 1 := (mem_filter.mp l).2
    have hit : w ∈ neighborsIn A P v := mem_neighbors.mpr ⟨t,e.symm⟩
    exact ⟨v,l,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hit)
      (by rw [one,card_singleton])).symm⟩
  obtain ⟨a,ma,ea⟩ := owner r (by rw [eq]; simp)
  obtain ⟨b,mb,eb⟩ := owner s (by rw [eq]; simp)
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

theorem Full.different (h : Full A D P) (i : x ∈ D \ singles A D P)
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

end Erdos151.MarkSums.SixBlanks.PairCut
