import MathProofs.Erdos151.RamseyJoin97

/-! On the thirteen unpriced tables a vertex of cut degree two
has two neighbors with cut degrees (2,4) or (3,3). A minimum full
degree of five excludes the first possibility and forces all three
full degrees and both intersections in the second. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97

def nine : Family :=
  [mask19_38_0,mask19_38_2,mask19_38_4,mask19_38_5,mask19_38_6,
   mask19_38_7,mask19_38_8,mask19_38_9,mask19_38_10]

def adj (g : List ℕ) (i : ℕ) :=
  (range g.length).filter fun j => (g.getD i 0).testBit j = true

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem shape : ∀ g ∈ exceptions, 0 < g.length ∧ (adj g 0).card = 2 ∧
    ((g ∈ nine ∧ ∀ j ∈ adj g 0, (adj g j).card = 3) ∨
      (1 ∈ adj g 0 ∧ (adj g 1).card = 2)) := by decide +kernel

noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {S Q : Finset V} {f : ℕ → V}
  {g : List ℕ} {v y a : V}

theorem degree (r : Layout G Q g f) {i : ℕ} (u : i < g.length) :
    (neighborsIn G Q (f i)).card = (adj g i).card := by
  have inj : Set.InjOn f ↑(range g.length) :=
    fun i p j q => r.inj i (mem_range.mp p) j (mem_range.mp q)
  have full : (range g.length).image f = Q := by
    refine Subset.antisymm (image_subset_iff.mpr (fun i p => r.point i (mem_range.mp p))) ?_
    intro x p
    obtain ⟨i,e,t⟩ := r.onto x p
    exact mem_image.mpr ⟨i,mem_range.mpr e,t⟩
  rw [neighborsIn,← full,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  exact congrArg card (filter_congr (fun j l => (r.edge i u j (mem_range.mp l)).symm))

theorem split_degree (my : y ∈ dual G S v) :
    (neighborsIn G S y).card =
      (neighborsIn G (dual G S v) y).card + (label G S v y).card := by
  have apart : Disjoint (neighborsIn G (dual G S v) y) (label G S v y) :=
    disjoint_left.mpr fun _ p q =>
      (mem_dual.mp (mem_neighbors.mp p).1).2.2 (mem_label.mp q).2.1
  have eq : neighborsIn G S y = neighborsIn G (dual G S v) y ∪ label G S v y := by
    ext z
    have ne : G.Adj y z → z ≠ v := by
      rintro e rfl
      exact (mem_dual.mp my).2.2 e.symm
    simp only [mem_union,mem_neighbors,mem_label,mem_dual]
    tauto
  rw [eq,card_union_of_disjoint apart]

theorem shared (h : Thin G S 7) (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card)
    (d : (neighborsIn G S v).card = 5) (my : y ∈ dual G S v) (ma : a ∈ dual G S v)
    (edge : G.Adj y a) (two : (neighborsIn G (dual G S v) y).card = 2)
    (three : (neighborsIn G (dual G S v) a).card ≤ 3) :
    (neighborsIn G S y).card = 5 ∧ (neighborsIn G S a).card = 5 ∧
    (label G S v y).card = 3 ∧ (label G S v a).card = 2 ∧
    (neighborsIn G (dual G S v) a).card = 3 ∧
    label G S v y ∪ label G S v a = neighborsIn G S v := by
  have i := (mem_dual.mp my).1
  have j := (mem_dual.mp ma).1
  have sub : label G S v y ∪ label G S v a ⊆ neighborsIn G S v :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have eq := card_union_of_disjoint (h.distinct_labels i j edge v)
  have := card_le_card sub
  have := min y i
  have := min a j
  have := split_degree my
  have := split_degree ma
  exact ⟨by omega,by omega,by omega,by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩

theorem paired [Fintype V] (test : priced19) (h : Thin G S 7) (n : S.card = 25)
    (budget : mass G S ≤ 128) (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card)
    (i : v ∈ S) (d : (neighborsIn G S v).card = 5) (cut : mass G (dual G S v) = 76) :
    ∃ g ∈ nine, ∃ f, Layout G (dual G S v) g f ∧
      (neighborsIn G (dual G S v) (f 0)).card = 2 ∧
      (∀ a ∈ neighborsIn G (dual G S v) (f 0),
        (neighborsIn G S (f 0)).card = 5 ∧ (neighborsIn G S a).card = 5 ∧
        (label G S v (f 0)).card = 3 ∧ (label G S v a).card = 2 ∧
        (neighborsIn G (dual G S v) a).card = 3 ∧
        label G S v (f 0) ∪ label G S v a = neighborsIn G S v) := by
  have := dual_size (G := G) i
  obtain ⟨g,u,f,r⟩ := covered19_38 (h.away i) (by omega) cut
  have left : g ∈ exceptions := by
    by_contra out
    obtain ⟨_,_,_,valid,cost,sep⟩ := test g u out
    obtain ⟨xs,mem⟩ := budget_survivor h i r d (t := 21) (by omega) false
    rw [Weight97.empty valid cost sep] at mem
    exact List.not_mem_nil mem
  obtain ⟨z,two,good|bad⟩ := shape g left
  · rw [← degree r z] at two
    refine ⟨g,good.1,f,r,two,?_⟩
    intro a e
    obtain ⟨m,edge⟩ := mem_neighbors.mp e
    obtain ⟨j,l,rfl⟩ := r.onto a m
    have b := good.2 j (mem_filter.mpr ⟨mem_range.mpr l,(r.edge _ z j l).mpr edge⟩)
    exact shared h min d (r.point 0 z) m edge two ((degree r l).trans b).le
  obtain ⟨l,e⟩ := mem_filter.mp bad.1
  have a := mem_range.mp l
  have b := (degree r a).trans bad.2
  have := shared h min d (r.point 0 z) (r.point 1 a) ((r.edge 0 z 1 a).mp e)
    ((degree r z).trans two) (by omega)
  omega

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
