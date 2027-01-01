import MathProofs.Erdos151.RamseyEdges

/-! In a set of ten vertices of ambient degree at most seven, an
independent neighborhood needs many contacts outside the set. Counting
the resulting bounds on the sum of the internal degrees of its members
gives at most twenty internal edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S U I : Finset V} {k : ℕ}

/-- The vertices outside U missed by I have independence cap k - |I|. -/
theorem Thin.outside_incidence (h : Thin G S k) (small : k ≤ 9)
    (sub : U ⊆ S) (inc : I ⊆ U) (ind : Independent G I) :
    (S \ U).card < cutoff (k - I.card) + ∑ x ∈ I, (neighborsIn G (S \ U) x).card := by
  let D := S \ U
  let B := I.biUnion (neighborsIn G D)
  have bd : B ⊆ D := by
    intro y m
    obtain ⟨_,_,p⟩ := mem_biUnion.mp m
    exact (mem_neighbors.mp p).1
  have thin : Thin G (D \ B) (k - I.card) := by
    have ss : D \ B ⊆ S := sdiff_subset.trans (show D ⊆ S from sdiff_subset)
    refine ⟨(h.restrict ss).tf,?_⟩
    intro J j free
    have out : J ⊆ D := j.trans sdiff_subset
    have dis : Disjoint I J := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (out b)).2 (inc a)
    have cross {x y} (a : x ∈ I) (b : y ∈ J) (e : G.Adj x y) : False :=
      (mem_sdiff.mp (j b)).2 (mem_biUnion.mpr ⟨x,a,mem_neighbors.mpr ⟨out b,e⟩⟩)
    have cap := h.cap (I ∪ J) (union_subset (inc.trans sub) (out.trans sdiff_subset)) (by
      intro x y a b e
      rcases mem_union.mp a with l|l <;> rcases mem_union.mp b with r|r
      · exact ind l r e
      · exact cross l r e
      · exact cross r l e.symm
      exact free l r e)
    rw [card_union_of_disjoint dis] at cap
    omega
  have size := (edge_bounds _ (by omega : k - I.card ≤ 9) thin).1
  rw [card_sdiff_of_subset bd] at size
  have cost : B.card ≤ ∑ x ∈ I, (neighborsIn G D x).card := card_biUnion_le
  change D.card < cutoff (k - I.card) + ∑ x ∈ I, (neighborsIn G D x).card
  omega

theorem Thin.internal_rowsum (h : Thin G S k) (small : k ≤ 9)
    (sub : U ⊆ S) {b : ℕ} (low : ∀ x ∈ U, (neighborsIn G S x).card ≤ b)
    {v : V} (m : v ∈ U) :
    (S \ U).card + rowsum G U v <
      cutoff (k - (neighborsIn G U v).card) + (neighborsIn G U v).card * b := by
  have contacts := h.outside_incidence small sub (show neighborsIn G U v ⊆ U from filter_subset _ _)
    (neighbors_independent (h.restrict sub).tf m)
  have each (x) (i : x ∈ neighborsIn G U v) :
      (neighborsIn G (S \ U) x).card + (neighborsIn G U x).card ≤ b := by
    have eq : neighborsIn G (S \ U) x = neighborsIn G S x \ neighborsIn G U x := by
      ext y
      simp only [mem_neighbors,mem_sdiff]
      tauto
    have inc : neighborsIn G U x ⊆ neighborsIn G S x := filter_subset_filter _ sub
    rw [eq,card_sdiff_add_card_eq_card inc]
    exact low x (mem_neighbors.mp i).1
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul] at t
  unfold rowsum
  omega

/-- Sum the neighborhood bound before specializing the order of U. -/
theorem Thin.low_mass (h : Thin G S 8) (n : S.card = 34)
    (sub : U ⊆ S) (low : ∀ x ∈ U, (neighborsIn G S x).card ≤ 7) :
    7 * mass G U ≤ U.card * (U.card + 19) := by
  have line : ∀ d ≤ 7, cutoff (8 - d) + d * 7 + 7 * d ≤ d * d + 54 := by
    decide +kernel
  have each (v) (m : v ∈ U) :
      rowsum G U v + 7 * (neighborsIn G U v).card ≤
        (neighborsIn G U v).card * (neighborsIn G U v).card + (U.card + 19) := by
    have t := h.internal_rowsum (by decide) sub low m
    rw [card_sdiff_of_subset sub,n] at t
    have d : (neighborsIn G U v).card ≤ 7 :=
      (card_le_card (filter_subset_filter (G.Adj v) sub)).trans (low v m)
    have := line _ d
    omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,rowsum_total,← mul_sum,sum_const,smul_eq_mul,← mass] at t
  omega

/-- A bound for any ten low-degree vertices, without a labeling. -/
theorem Thin.ten_low (h : Thin G S 8) (n : S.card = 34)
    (sub : U ⊆ S) (u : U.card = 10) (low : ∀ x ∈ U, (neighborsIn G S x).card ≤ 7) :
    mass G U ≤ 40 := by
  have t := h.low_mass n sub low
  rw [u] at t
  obtain ⟨_,even⟩ := mass_even G U
  omega

end Erdos151
