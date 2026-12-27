import MathProofs.Erdos151.RamseyTripleClasses

/-! Outside a complete block on two pairs of complementary triples,
a vertex has at most one contact with the block. The two sets that
can be extended by a whole side partition all 26 nontriples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label} {x a b : Point}

private theorem across (p : Profile A L) (s : Square L K)
    (i : a ∈ cls L K) (j : b ∈ cls L (other K)) : A.Adj a b := by
  have t := p.full s.three i s.right
  rw [← t] at j
  exact (mem_neighbors.mp j).2

private theorem same_side (p : Profile A L) (s : Square L K)
    (small : (L x).card ≤ 2) (i : a ∈ cls L K) (j : b ∈ cls L K)
    (u : A.Adj x a) (v : A.Adj x b) : a = b := by
  by_contra ne
  have out : x ∉ cls L (other K) := by
    intro m
    rw [mem_cls.mp m,other_three s.three] at small
    omega
  have sub : insert x (cls L (other K)) ⊆ label A univ a b := by
    intro z r
    rcases mem_insert.mp r with rfl|w
    · exact mem_label.mpr ⟨mem_univ _,u.symm,v.symm⟩
    exact mem_label.mpr ⟨mem_univ _,across p s i w,across p s j w⟩
  have n := card_le_card sub
  rw [card_insert_of_notMem out,s.right] at n
  have t := block_sub (L := L) s.three
  have := LowPairs.common p.rows.thin ne
    (p.six a (t (mem_union_left _ i))).le (p.six b (t (mem_union_left _ j))).le (by decide)
  omega

theorem Profile.at_most_one (p : Profile A L) (s : Square L K)
    (small : (L x).card ≤ 2) : (neighborsIn A (block L K) x).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b i j
  obtain ⟨m,u⟩ := mem_neighbors.mp i
  obtain ⟨n,v⟩ := mem_neighbors.mp j
  have avoid := p.rows.thin.tf (mem_univ x) (mem_univ a) (mem_univ b) u v
  rcases mem_union.mp m with r|r <;> rcases mem_union.mp n with t|t
  · exact same_side p s small r t u v
  · exact (avoid (across p s r t)).elim
  · exact (avoid (across p s t r).symm).elim
  exact same_side p s.flip small r t u v

theorem Profile.within (p : Profile A L) (s : Square L J)
    (cover : block L K ∪ block L J = triples L) : Within L K := by
  intro x small
  by_cases first : L x ⊆ K
  · exact .inl first
  by_cases second : L x ⊆ other K
  · exact .inr second
  obtain ⟨a,u,v⟩ := not_subset.mp first
  obtain ⟨b,r,t⟩ := not_subset.mp second
  have i : b ∈ K := by simpa using t
  have many := p.two x (one_lt_card.mpr ⟨a,u,b,r,fun e => v (e.symm ▸ i)⟩)
  have sub : neighborsIn A (triples L) x ⊆ neighborsIn A (block L J) x := by
    intro y m
    obtain ⟨w,adj⟩ := mem_neighbors.mp m
    rw [← cover] at w
    refine mem_neighbors.mpr ⟨(mem_union.mp w).resolve_left ?_,adj⟩
    intro h
    have d := disjoint_left.mp (p.rows.apart _ _ adj)
    rcases mem_block.mp h with eq|eq
    · exact d r (by rw [eq]; exact i)
    exact d u (by rw [eq,mem_other]; exact v)
  have := (card_le_card sub).trans (p.at_most_one s small)
  omega

private def kept (A : SimpleGraph Point) (L : Point → Label) (K : Label) :=
  univ.filter fun x => (L x).card ≤ 2 ∧ L x ⊆ K ∧ ∀ y ∈ cls L K, ¬ A.Adj x y

private theorem kept_bound (p : Profile A L) (s : Square L K) :
    (kept A L K).card ≤ 13 := by
  have h : Thin A (kept A L K) 4 :=
    p.adjoin s.three (by rw [s.left] <;> decide) (fun _ i => (mem_filter.mp i).2)
  have n := (edge_bounds 4 (by decide) h).1
  change (kept A L K).card < 14 at n
  omega

private theorem kept_nonblank (p : Profile A L) (small : (L x).card ≤ 2)
    (pos : 0 < (L x).card) (sub : L x ⊆ K) : x ∈ kept A L K := by
  obtain ⟨a,m⟩ := card_pos.mp pos
  refine mem_filter.mpr ⟨mem_univ _,small,sub,?_⟩
  intro y i adj
  exact disjoint_left.mp (p.rows.apart _ _ adj) m (by rw [mem_cls.mp i]; exact sub m)

private theorem kept_cover (p : Profile A L) (s : Square L K) (u : Within L K) :
    univ \ triples L ⊆ kept A L K ∪ kept A L (other K) := by
  intro x i
  have no := (mem_sdiff.mp i).2
  simp only [mem_triple] at no
  have small : (L x).card ≤ 2 := by have := p.small x; omega
  apply mem_union.mpr
  by_cases pos : 0 < (L x).card
  · exact (u x small).imp (kept_nonblank p small pos) (kept_nonblank p small pos)
  have empty := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
  by_cases miss : ∀ y ∈ cls L K, ¬ A.Adj x y
  · exact .inl (mem_filter.mpr ⟨mem_univ _,small,by rw [empty]; exact empty_subset _,miss⟩)
  push Not at miss
  obtain ⟨a,m,e⟩ := miss
  refine .inr (mem_filter.mpr ⟨mem_univ _,small,by rw [empty]; exact empty_subset _,?_⟩)
  intro b n f
  exact p.rows.thin.tf (mem_univ x) (mem_univ a) (mem_univ b) e f (across p s m n)

/-- A blank missing the whole block would be counted on both sides. -/
theorem Profile.blank_hit (p : Profile A L) (s : Square L K) (u : Within L K)
    (size : (triples L).card = 8) (i : x ∈ blank L) :
    1 ≤ (neighborsIn A (block L K) x).card := by
  have low := card_le_card (kept_cover p s u)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size] at low
  have total := card_union_add_card_inter (kept A L K) (kept A L (other K))
  have := kept_bound p s
  have := kept_bound p s.flip
  have dis : (kept A L K ∩ kept A L (other K)).card = 0 := by omega
  by_contra! bad
  have miss (y) (j : y ∈ block L K) (e : A.Adj x y) : False := by
    have := card_pos.mpr (show (neighborsIn A (block L K) x).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨j,e⟩⟩)
    omega
  have zero := (mem_filter.mp i).2
  have sub (C : Label) : L x ⊆ C := by rw [card_eq_zero.mp zero]; exact empty_subset _
  have both : x ∈ kept A L K ∩ kept A L (other K) :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,sub _,fun y j => miss y (mem_union_left _ j)⟩,
      mem_filter.mpr ⟨mem_univ _,by omega,sub _,fun y j => miss y (mem_union_right _ j)⟩⟩
  rw [card_eq_zero.mp dis] at both
  exact notMem_empty _ both

end Erdos151.MarkSums.TripleBlocks
