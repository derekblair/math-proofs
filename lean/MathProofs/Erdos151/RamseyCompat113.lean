import MathProofs.Erdos151.RamseyWindow112
import MathProofs.Erdos151.RamseyMaximalRows

/-! A necessary condition on the maximal rows in the outer search.
The cutoff 24 at cap six suffices to prove distinctness. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104 ActiveCuts Window94

variable {A : SimpleGraph V} {S N D L : Finset V} {x y : V}

/-- Delete two row vertices. The remaining five row vertices and
every column outside both rows survive. -/
theorem Extension.pair_cut (h : Extension A S N D L)
    (i : x ∈ N) (j : y ∈ N) (ne : x ≠ y) :
    Thin A ((S \ (neighborsIn A S x ∪ neighborsIn A S y)) ∪ (N \ {x,y})) 6 := by
  have keep : y ∈ dual A (S ∪ N) x :=
    mem_dual.mpr ⟨mem_union_right _ j,ne.symm,h.free i j⟩
  apply ((h.cap.away (mem_union_right _ i)).away keep).restrict
  intro z k
  rcases mem_union.mp k with a|a
  · obtain ⟨m,out⟩ := mem_sdiff.mp a
    have dis := disjoint_left.mp h.dis m
    have u : z ≠ x := fun e => dis (e.symm ▸ i)
    have v : z ≠ y := fun e => dis (e.symm ▸ j)
    exact mem_dual.mpr ⟨mem_dual.mpr ⟨mem_union_left _ m,u,
      fun f => out (mem_union_left _ (mem_neighbors.mpr ⟨m,f⟩))⟩,v,
      fun f => out (mem_union_right _ (mem_neighbors.mpr ⟨m,f⟩))⟩
  obtain ⟨m,out⟩ := mem_sdiff.mp a
  simp only [mem_insert,mem_singleton,not_or] at out
  exact mem_dual.mpr ⟨mem_dual.mpr ⟨mem_union_right _ m,out.1,h.free i m⟩,
    out.2,h.free j m⟩

theorem Extension.pair_size (h : Extension A S N D L)
    (i : x ∈ N) (j : y ∈ N) (ne : x ≠ y) :
    8 ≤ (neighborsIn A S x ∪ neighborsIn A S y).card := by
  have bound := (edge_bounds 6 (by decide) (h.pair_cut i j ne)).1
  have rows : ({x,y} : Finset V) ⊆ N := insert_subset i (singleton_subset_iff.mpr j)
  have cols : neighborsIn A S x ∪ neighborsIn A S y ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have apart : Disjoint (S \ (neighborsIn A S x ∪ neighborsIn A S y)) (N \ {x,y}) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp h.dis (mem_sdiff.mp a).1 (mem_sdiff.mp b).1
  rw [card_union_of_disjoint apart,card_sdiff_of_subset cols,card_sdiff_of_subset rows,
    card_pair_eq_two_iff.mpr ne,h.size,h.rows] at bound
  change 26 - (neighborsIn A S x ∪ neighborsIn A S y).card + (7 - 2) < 24 at bound
  omega

/-- A graph of 26 columns must supply these seven maximal rows
before any test of restoring the shorter rows is necessary. -/
def Compatible113 (A : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ R : Finset (Finset V), R.card = 7 ∧
    (∀ J ∈ R, MaxRow A S J ∧ 6 ≤ J.card ∧ J.card ≤ 7) ∧
    5 ≤ (R.filter fun J => J.card = 7).card ∧
    ∀ J ∈ R, ∀ K ∈ R, J ≠ K → ∀ I ⊆ S, I.card = 7 → Independent A I →
      ¬ Disjoint I (J ∪ K)

set_option maxHeartbeats 800000 in
theorem Extension.compatible (h : Extension A S N D L) : Compatible113 A S := by
  have enlarge (a) (i : a ∈ N) : ∃ J, neighborsIn A S a ⊆ J ∧ MaxRow A S J := by
    have ind : Independent A (neighborsIn A S a) :=
      (neighbors_independent h.cap.tf (mem_union_right _ i)).subset
        (filter_subset_filter _ subset_union_left)
    exact exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ S ∧ Independent A I) _ ⟨filter_subset _ _,ind⟩
  choose! f sub mx using enlarge
  have hi (a) (i : a ∈ N) : (f a).card ≤ 7 :=
    h.core.cap _ (mx a i).1.1 (mx a i).1.2
  have inj : Set.InjOn f ↑N := by
    intro a i b j eq
    by_contra ne
    have incl : neighborsIn A S b ⊆ f a := by rw [eq]; exact sub b j
    have u := (h.pair_size i j ne).trans (card_le_card (union_subset (sub a i) incl))
    exact (show ¬ 8 ≤ 7 by decide) (u.trans (hi a i))
  refine ⟨N.image f,(card_image_of_injOn inj).trans h.rows,?_,?_,?_⟩
  · intro J t
    obtain ⟨a,i,rfl⟩ := mem_image.mp t
    have := card_le_card (sub a i)
    have len := h.length a i
    refine ⟨mx a i,?_,hi a i⟩
    split at len <;> omega
  · have part : N \ D ⊆ N := sdiff_subset
    have many : (N \ D).image f ⊆ (N.image f).filter fun J => J.card = 7 := by
      intro J t
      obtain ⟨a,k,rfl⟩ := mem_image.mp t
      obtain ⟨i,out⟩ := mem_sdiff.mp k
      have len := h.length a i
      rw [ite_eq_right out] at len
      have := card_le_card (sub a i)
      have := hi a i
      exact mem_filter.mpr ⟨mem_image_of_mem f i,by omega⟩
    have cut : Set.InjOn f ↑(N \ D) :=
      fun _ i _ j => inj (part i) (part j)
    have n := card_le_card many
    rw [card_image_of_injOn cut,card_sdiff_of_subset h.small,h.rows,h.two] at n
    exact n
  intro J u K v ne I inside size ind miss
  obtain ⟨a,i,rfl⟩ := mem_image.mp u
  obtain ⟨b,j,rfl⟩ := mem_image.mp v
  have keep : I ⊆ (S \ (neighborsIn A S a ∪ neighborsIn A S b)) ∪ (N \ {a,b}) := by
    intro z t
    exact mem_union_left _ (mem_sdiff.mpr ⟨inside t,fun w => disjoint_left.mp miss t
      (union_subset_union (sub a i) (sub b j) w)⟩)
  have := (h.pair_cut i j (fun e => ne (congrArg f e))).cap _ keep ind
  omega

/-- It suffices to check absence of compatible maximal rows on
the 26-vertex graphs meeting a given minimum test. -/
theorem exclude_of_incompatible {batch : List (ℕ × ℕ)}
    (test : ∀ {G : SimpleGraph V} {T : Finset V}, Thin G T 7 → T.card = 26 →
      mass G T = 154 → Minimum G T 10 batch → ¬ Compatible113 G T) :
    Exclude batch := by
  intro G T R C B extn cut
  exact test extn.core extn.size extn.edges cut extn.compatible

end Erdos151.Quiet111
