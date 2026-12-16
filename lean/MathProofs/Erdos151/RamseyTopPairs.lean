import MathProofs.Erdos151.RamseyMatching

/-! Equality on nonedges forces regularity on the high vertices.
If their degree is one, all sixteen low vertices lie in clusters of
four, with at most one neighbor in any other cluster. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {u v w x : V} {T : Finset V}

theorem Floor20.crossings (h : Floor20 G S) :
    4 ≤ mass G (tops G S) := by
  have sub : tops G S ⊆ S := filter_subset _ _
  have low (x) (m : x ∈ S \ tops G S) : (neighborsIn G (tops G S) x).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    have d := h.thin.range20 h.size h.edges a
    apply h.degree_low a
    by_contra ne
    exact b (mem_filter.mpr ⟨a,by omega⟩)
  have t := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub,h.size,h.four] at t
  have eq := sum_sdiff (f := fun x => (neighborsIn G (tops G S) x).card) sub
  rw [incidence_flip G S,sum_congr rfl (show ∀ x ∈ tops G S,
    (neighborsIn G S x).card = 5 from fun _ m => (mem_filter.mp m).2),
    sum_const,smul_eq_mul,h.four] at eq
  unfold mass
  omega

theorem Floor20.regular (h : Floor20 G S) :
    Uniform G (tops G S) 1 ∨ Uniform G (tops G S) 2 := by
  have least (x) (m : x ∈ tops G S) : 1 ≤ (neighborsIn G (tops G S) x).card := by
    by_contra! none
    have zero : Uniform G (tops G S) 0 := by
      intro y u
      by_cases d : x = y
      · subst y; omega
      have no : ¬ G.Adj x y := fun e => (not_le.mpr none)
        (card_pos.mpr ⟨y,mem_neighbors.mpr ⟨u,e⟩⟩)
      have := h.equal_nonedge m u d no
      omega
    have eq := zero.count
    have := h.crossings
    rw [mul_zero] at eq
    omega
  by_cases reg : Uniform G (tops G S) 2
  · exact .inr reg
  unfold Uniform at reg
  push Not at reg
  obtain ⟨x,m,d⟩ := reg
  have one : (neighborsIn G (tops G S) x).card = 1 := by
    have := least x m
    have := (h.degree_high m).1
    omega
  left
  intro y u
  by_cases same : x = y
  · exact same ▸ one
  by_cases no : ¬ G.Adj x y
  · exact (h.equal_nonedge m u same no).symm.trans one
  have e := not_not.mp no
  by_contra ne
  have all : (tops G S).erase y ⊆ neighborsIn G (tops G S) y := by
    intro z a
    obtain ⟨diff,t⟩ := mem_erase.mp a
    apply mem_neighbors.mpr
    refine ⟨t,?_⟩
    by_cases eq : x = z
    · exact eq ▸ e.symm
    have nx : ¬ G.Adj x z := fun ez => diff
      (card_le_one_iff.mp one.le (mem_neighbors.mpr ⟨t,ez⟩) (mem_neighbors.mpr ⟨u,e⟩))
    by_contra ny
    exact ne ((h.equal_nonedge u t diff.symm ny).trans
      ((h.equal_nonedge m t eq nx).symm.trans one))
  have := card_le_card all
  rw [card_erase_of_mem u,h.four] at this
  have := (h.degree_high u).1
  omega

theorem Floor20.covered (h : Floor20 G S) (r : Uniform G (tops G S) 1) :
    S \ tops G S = (tops G S).biUnion (cluster G S) := by
  have sub : tops G S ⊆ S := filter_subset _ _
  have dis : (↑(tops G S) : Set V).PairwiseDisjoint (cluster G S) := by
    intro v a w b ne
    exact disjoint_left.mpr fun _ t u => ne (h.unique a b t u)
  symm
  apply eq_of_subset_of_card_le
  · intro x m
    obtain ⟨v,_,a⟩ := mem_biUnion.mp m
    obtain ⟨mx,_,d⟩ := mem_cluster.mp a
    exact mem_sdiff.mpr ⟨mx,fun u => by have := (mem_filter.mp u).2; omega⟩
  · have four (v) (a : v ∈ tops G S) : (cluster G S v).card = 4 := by
      have := h.degree_high a
      have := r v a
      omega
    rw [card_biUnion dis,sum_congr rfl four,sum_const,smul_eq_mul,
      card_sdiff_of_subset sub,h.size,h.four]

theorem Floor20.complete (h : Floor20 G S) (r : Uniform G (tops G S) 1)
    (a : v ∈ tops G S) (b : w ∈ tops G S) (ne : v ≠ w)
    (m : x ∈ cluster G S v) : (neighborsIn G (cluster G S w) x).card = 1 := by
  obtain ⟨mx,e,d⟩ := mem_cluster.mp m
  have per (u) (p : u ∈ tops G S) : (neighborsIn G (cluster G S u) x).card ≤ 1 := by
    apply h.scarce p mx
    rintro rfl
    have := (mem_filter.mp p).2
    omega
  have zero : (neighborsIn G (cluster G S v) x).card = 0 := by
    by_contra! pos
    obtain ⟨y,t⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    obtain ⟨q,xy⟩ := mem_neighbors.mp t
    obtain ⟨my,vy,_⟩ := mem_cluster.mp q
    exact h.thin.tf (mem_filter.mp a).1 mx my e vy xy
  have bound := h.degree_low mx d
  have split := sum_sdiff (f := fun y => if G.Adj x y then 1 else 0)
    (show tops G S ⊆ S from filter_subset _ _)
  simp only [← card_filter] at split
  change (neighborsIn G (S \ tops G S) x).card + (neighborsIn G (tops G S) x).card =
    (neighborsIn G S x).card at split
  have dis : (↑(tops G S) : Set V).PairwiseDisjoint (cluster G S) :=
    fun _ p _ q diff => disjoint_left.mpr fun _ t u => diff (h.unique p q t u)
  have eq : (neighborsIn G (S \ tops G S) x).card =
      ∑ i ∈ tops G S, (neighborsIn G (cluster G S i) x).card := by
    rw [h.covered r]
    simp only [neighborsIn,card_filter,sum_biUnion dis]
  rw [eq,← add_sum_erase _ _ a,zero,d] at split
  by_contra diff
  have sub := erase_subset v (tops G S)
  have lt := sum_lt_sum (s := (tops G S).erase v) (fun i p => per i (sub p))
    ⟨w,mem_erase.mpr ⟨ne.symm,b⟩,lt_of_le_of_ne (per w b) diff⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem a,h.four] at lt
  omega

end Erdos151
