import MathProofs.Erdos151.RamseyLeafEdge

/-! Two repeated copies in a three-vertex block miss both
ends of the other edge. Each end has just one triple neighbor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {K J : Label}

theorem no_small_split (p : Five A L) (k : K.card = 3) (j : J.card = 3)
    (two : (block L K).card = 2) (three : (block L J).card = 3)
    (sep : Disjoint (block L K) (block L J))
    (cover : block L K ∪ block L J = triples L) : False := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
  have ia : a ∈ block L K := by rw [eq]; simp
  have ib : b ∈ block L K := by rw [eq]; simp
  have rest : triples L \ block L K = block L J := by
    rw [← cover]
    ext w
    simp only [mem_sdiff,mem_union]
    exact ⟨fun t => t.1.resolve_left t.2,fun t => ⟨.inr t,fun u => disjoint_left.mp sep u t⟩⟩
  have split := block_split p.rows k (triples L) (Subset.refl _) (block_sub k)
  rw [p.three_edges,rest] at split
  have ab : A.Adj a b := by
    by_contra out
    have ind : Independent A (block L K) := by
      rw [eq]
      intro u v l r e
      simp only [mem_insert,mem_singleton] at l r
      rcases l with rfl|rfl <;> rcases r with rfl|rfl <;>
        first | exact e.ne rfl | exact out e | exact out e.symm
    have zero : mass A (block L K) = 0 := links_independent ind
    have := p.forest j
    omega
  have one {w} (i : w ∈ block L K) : nt A L w ≤ 1 := by
    rcases mem_union.mp i with l|r
    · exact (card_le_card (opposite_class p.rows k l)).trans
        (p.one_copy (other_three k) (by rwa [block_other])).le
    have t := card_le_card (opposite_class p.rows (other_three k) r)
    rw [other_other,p.one_copy k two] at t
    exact t
  have repeatedSide : ∃ U : Label, U.card = 3 ∧ (cls L U).card = 2 ∧ block L U = block L J := by
    have := p.copies j
    have := p.copies (other_three j)
    rw [block_size] at three
    by_cases n : (cls L J).card = 2
    · exact ⟨J,j,n,rfl⟩
    exact ⟨other J,other_three j,by omega,block_other _ _⟩
  obtain ⟨U,u,n,h⟩ := repeatedSide
  obtain ⟨x,y,xy,pair⟩ := card_eq_two.mp n
  have ix : x ∈ cls L U := by rw [pair]; simp
  have iy : y ∈ cls L U := by rw [pair]; simp
  have left : x ∈ block L J := h.subset (mem_union_left _ ix)
  have right : y ∈ block L J := h.subset (mem_union_left _ iy)
  have cross {v w} (r : v ∈ block L J) (s : w ∈ block L K) : w ∈ dual A univ v :=
    p.avoid_block j r (block_sub k s) (disjoint_left.mp sep s)
  have := p.apart_edge (block_sub j left) (block_sub j right) (block_sub k ia)
    (block_sub k ib) ab (p.pair_free u ix iy xy) (cross left ia) (cross right ia)
    (cross left ib) (cross right ib)
  have := one ia
  have := one ib
  have := p.extra_edge ab
  rcases p.six_mass with m|m <;> omega

theorem large_block (p : Five A L) : ∃ K : Label, K.card = 3 ∧ (block L K).card = 4 := by
  obtain ⟨K,J,k,j,sep,cover⟩ := p.parts
  have n := card_union_of_disjoint sep
  rw [cover,p.size] at n
  by_cases a : (block L K).card = 4
  · exact ⟨K,k,a⟩
  by_cases b : (block L J).card = 4
  · exact ⟨J,j,b⟩
  have := p.proper k
  have := p.proper j
  exfalso
  by_cases t : (block L K).card = 2
  · exact p.no_small_split k j t (by omega) sep cover
  exact p.no_small_split j k (by omega) (by omega) sep.symm (by rwa [union_comm])

end Erdos151.MarkSums.WalkDeficit.Five
