import MathProofs.Erdos151.RamseyThreeGroups

/-! The high graph has degree two. For degree one, use any three
clusters of four and then insert the remaining high vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w : V}

omit [Fintype V] in
theorem Floor20.ind (h : Floor20 G S) (u : v ∈ tops G S) :
    Independent G (cluster G S v) := by
  intro x y a b
  obtain ⟨mx,p,_⟩ := mem_cluster.mp a
  obtain ⟨my,q,_⟩ := mem_cluster.mp b
  exact h.thin.tf (mem_filter.mp u).1 mx my p q

theorem Floor20.dis (h : Floor20 G S) (u : v ∈ tops G S) (t : w ∈ tops G S)
    (d : v ≠ w) : Disjoint (cluster G S v) (cluster G S w) :=
  disjoint_left.mpr fun _ x y => d (h.unique u t x y)

omit [Fintype V] in
theorem cluster_sub (G : SimpleGraph V) (S : Finset V) (v : V) : cluster G S v ⊆ S :=
  fun _ a => (mem_cluster.mp a).1

theorem Floor20.square (h : Floor20 G S) : Uniform G (tops G S) 2 := by
  rcases h.regular with one|two
  · exfalso
    obtain ⟨z,mz⟩ := card_pos.mp (show 0 < (tops G S).card by rw [h.four]; decide)
    have n : ((tops G S).erase z).card = 3 := by rw [card_erase_of_mem mz,h.four]
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp n
    have am : a ∈ (tops G S).erase z := by rw [eq]; simp
    have bm : b ∈ (tops G S).erase z := by rw [eq]; simp
    have cm : c ∈ (tops G S).erase z := by rw [eq]; simp
    obtain ⟨az,u⟩ := mem_erase.mp am
    obtain ⟨bz,t⟩ := mem_erase.mp bm
    obtain ⟨cz,p⟩ := mem_erase.mp cm
    have four (x) (i : x ∈ tops G S) : (cluster G S x).card = 4 := by
      have := h.degree_high i
      have := one x i
      omega
    have cross {x y} (i : x ∈ tops G S) (j : y ∈ tops G S) (d : x ≠ y) :
        Paired G (cluster G S x) (cluster G S y) := fun _ m => h.complete one i j d m
    obtain ⟨I,s,l,g⟩ := three_groups h.thin.tf (cluster_sub _ _ a) (cluster_sub _ _ b)
      (cluster_sub _ _ c) (h.dis u t ab) (h.dis u p ac) (h.dis t p bc)
      (h.ind u) (h.ind t) (h.ind p) (four a u) (four b t) (cross u t ab) (cross t p bc)
      (cross p u ac.symm) (cross t u ab.symm) (cross p t bc.symm) (cross u p ac)
    have data {x} (i : x ∈ I) : x ∈ S ∧ x ≠ z ∧ ¬ G.Adj z x := by
      have per {y} (v : y ∈ tops G S) (ne : y ≠ z) (j : x ∈ cluster G S y) :
          x ∈ S ∧ x ≠ z ∧ ¬ G.Adj z x := by
        obtain ⟨mx,_,dx⟩ := mem_cluster.mp j
        have dz := (mem_filter.mp mz).2
        exact ⟨mx,by rintro rfl; omega,fun e =>
          ne (h.unique v mz j (mem_cluster.mpr ⟨mx,e,dx⟩))⟩
      rcases mem_union.mp (s i) with j|j
      · exact (mem_union.mp j).elim (per u az) (per t bz)
      exact per p cz j
    have k := h.thin.cap _ (insert_subset (mem_filter.mp mz).1
      (show I ⊆ S from fun _ i => (data i).1)) (g.insert_with fun _ i => (data i).2.2)
    rw [card_insert_of_notMem (show z ∉ I from fun i => (data i).2.1 rfl),l] at k
    omega
  · exact two

end Erdos151
