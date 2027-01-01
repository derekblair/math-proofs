import MathProofs.Erdos151.RamseyTripleNeighbors

/-! Adjacent triples use complementary labels. A side of size two
forces two opposite copies. Larger sides constrain the private groups. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x : Point}

def other (K : Label) : Label := univ \ K

@[simp] theorem mem_other {a : Fin 6} : a ∈ other K ↔ a ∉ K := by simp [other]
@[simp] theorem other_other (K : Label) : other (other K) = K := by ext; simp

theorem other_three (k : K.card = 3) : (other K).card = 3 := by
  rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,k]

def block (L : Point → Label) (K : Label) := cls L K ∪ cls L (other K)

theorem mem_block : x ∈ block L K ↔ L x = K ∨ L x = other K := by
  simp only [block,mem_union,mem_cls]

@[simp] theorem block_other (L : Point → Label) (K : Label) :
    block L (other K) = block L K := by simp only [block,other_other,union_comm]

theorem block_sub (k : K.card = 3) : block L K ⊆ triples L := by
  intro z i
  rw [mem_triple]
  rcases mem_block.mp i with e|e
  · rw [e,k]
  rw [e,other_three k]

theorem block_size (L : Point → Label) (K : Label) :
    (block L K).card = (cls L K).card + (cls L (other K)).card := by
  have ne : K ≠ other K := by
    intro e
    have u : (0 : Fin 6) ∈ K ↔ (0 : Fin 6) ∈ other K := by rw [← e]
    rw [mem_other] at u
    tauto
  exact card_union_of_disjoint (cls_disjoint ne)

def Within (L : Point → Label) (K : Label) : Prop :=
  ∀ x, (L x).card ≤ 2 → L x ⊆ K ∨ L x ⊆ other K

theorem opposite_class (h : Rows A L) (k : K.card = 3) (i : x ∈ cls L K) :
    neighborsIn A (triples L) x ⊆ cls L (other K) := by
  intro z m
  obtain ⟨t,e⟩ := mem_neighbors.mp m
  have sub : L z ⊆ other K := by
    intro a u
    rw [mem_other,← mem_cls.mp i]
    exact fun v => disjoint_left.mp (h.apart _ _ e) v u
  exact mem_cls.mpr (eq_of_subset_of_card_le sub (by rw [other_three k,mem_triple.mp t] <;> decide))

theorem Profile.opposite (p : Profile A L) (k : K.card = 3) (i : x ∈ cls L K) :
    neighborsIn A (triples L) x ⊆ cls L (other K) :=
  opposite_class p.rows k i

theorem Profile.full (p : Profile A L) (k : K.card = 3) (i : x ∈ cls L K)
    (two : (cls L (other K)).card = 2) :
    neighborsIn A (triples L) x = cls L (other K) := by
  have h := p.two x (by rw [mem_cls.mp i,k] <;> decide)
  exact eq_of_subset_of_card_le (p.opposite k i) (by omega)

private theorem Profile.paired (p : Profile A L) (k : K.card = 3)
    (two : (cls L K).card = 2) : (cls L (other K)).card ≤ 2 := by
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < (cls L K).card by omega)
  have t := block_sub (L := L) k
  have small := LowPairs.common p.rows.thin ne
    (p.six a (t (mem_union_left _ i))).le (p.six b (t (mem_union_left _ j))).le (by decide)
  have sub : cls L (other K) ⊆ label A univ a b := by
    intro z u
    have eq := p.full (other_three k) u (by rw [other_other,two])
    rw [other_other] at eq
    rw [← eq] at i j
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm,(mem_neighbors.mp j).2.symm⟩
  have := card_le_card sub
  omega

/-- Extend independent sets inside K missing the copies by the entire class. -/
theorem adjoin_class (h : Rows A L) (k : K.card = 3) {U : Finset Point} {n : ℕ}
    (enough : 6 ≤ n + (cls L K).card)
    (good : ∀ x ∈ U, (L x).card ≤ 2 ∧ L x ⊆ K ∧ ∀ y ∈ cls L K, ¬ A.Adj x y) :
    Thin A U n := by
  refine ⟨(h.thin.restrict (subset_univ U)).tf,?_⟩
  intro I sub ind
  have dis : Disjoint I (cls L K) := by
    apply disjoint_left.mpr
    intro z m r
    have sz := (good z (sub m)).1
    rw [mem_cls.mp r,k] at sz
    omega
  have joint : Independent A (I ∪ cls L K) := by
    intro a b i j e
    rcases mem_union.mp i with u|u <;> rcases mem_union.mp j with v|v
    · exact ind u v e
    · exact (good a (sub u)).2.2 b v e
    · exact (good b (sub v)).2.2 a u e.symm
    obtain ⟨c,m⟩ := card_pos.mp (show 0 < K.card by omega)
    have hi : c ∈ L a := by rw [mem_cls.mp u]; exact m
    exact disjoint_left.mp (h.apart _ _ e) hi (by rw [mem_cls.mp v]; exact m)
  have marks : (I ∪ cls L K).biUnion L ⊆ K := by
    intro a m
    obtain ⟨z,i,j⟩ := mem_biUnion.mp m
    rcases mem_union.mp i with u|u
    · exact (good z (sub u)).2.1 j
    rwa [mem_cls.mp u] at j
  have total := h.marks _ joint
  rw [card_union_of_disjoint dis] at total
  have := card_le_card marks
  omega

theorem Profile.adjoin (p : Profile A L) (k : K.card = 3) {U : Finset Point} {n : ℕ}
    (enough : 6 ≤ n + (cls L K).card)
    (good : ∀ x ∈ U, (L x).card ≤ 2 ∧ L x ⊆ K ∧ ∀ y ∈ cls L K, ¬ A.Adj x y) :
    Thin A U n :=
  adjoin_class p.rows k enough good

private def singles (L : Point → Label) (K : Label) := (once L).filter fun z => L z ⊆ K

private theorem Profile.side (p : Profile A L) (k : K.card = 3) {n : ℕ}
    (enough : 6 ≤ n + (cls L K).card) : Thin A (singles L K) n := by
  apply p.adjoin k enough
  intro z i
  obtain ⟨u,v⟩ := mem_filter.mp i
  obtain ⟨a,e⟩ := card_eq_one.mp (mem_once.mp u)
  have m : a ∈ L z := by rw [e]; exact mem_singleton_self _
  refine ⟨by rw [mem_once.mp u] <;> decide,v,?_⟩
  intro y j adj
  exact disjoint_left.mp (p.rows.apart _ _ adj) m (by rw [mem_cls.mp j]; exact v m)

private theorem Profile.no_large (p : Profile A L) (k : K.card = 3)
    (a : 4 ≤ (cls L K).card) (b : 3 ≤ (cls L (other K)).card) : False := by
  have low := (edge_bounds 2 (by decide) (p.side k (by omega))).1
  have high := (edge_bounds 3 (by decide) (p.side (other_three k) (by omega))).1
  change (singles L K).card < 6 at low
  change (singles L (other K)).card < 9 at high
  have sub : once L ⊆ singles L K ∪ singles L (other K) := by
    intro z i
    obtain ⟨w,eq⟩ := card_eq_one.mp (mem_once.mp i)
    by_cases m : w ∈ K
    · exact mem_union_left _ (mem_filter.mpr ⟨i,by rw [eq,singleton_subset_iff]; exact m⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨i,by rw [eq,singleton_subset_iff,mem_other]; exact m⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := p.private_min
  omega

private theorem Profile.sizes (p : Profile A L) (k : K.card = 3) (i : x ∈ cls L K) :
    ((cls L K).card = 2 ∧ (cls L (other K)).card = 2) ∨
    ((cls L K).card = 3 ∧ (cls L (other K)).card = 3) := by
  have b := (p.two x (by rw [mem_cls.mp i,k] <;> decide)).trans (card_le_card (p.opposite k i))
  obtain ⟨y,j⟩ := card_pos.mp (show 0 < (cls L (other K)).card by omega)
  have l := other_three k
  have a := (p.two y (by rw [mem_cls.mp j,l] <;> decide)).trans (card_le_card (p.opposite l j))
  rw [other_other] at a
  by_cases left : (cls L K).card = 2
  · have := p.paired k left
    exact .inl ⟨left,by omega⟩
  by_cases right : (cls L (other K)).card = 2
  · have lim := p.paired l right
    rw [other_other] at lim
    omega
  have low : (cls L K).card < 4 := lt_of_not_ge fun h => p.no_large k h (by omega)
  have high : (cls L (other K)).card < 4 := lt_of_not_ge fun h =>
    p.no_large l h (by rw [other_other]; omega)
  exact .inr ⟨by omega,by omega⟩

structure Square (L : Point → Label) (K : Label) : Prop where
  three : K.card = 3
  left : (cls L K).card = 2
  right : (cls L (other K)).card = 2

theorem Square.flip (s : Square L K) : Square L (other K) :=
  ⟨other_three s.three,s.right,by rw [other_other,s.left]⟩

theorem block_disjoint {a b : Point} (out : b ∉ block L (L a)) :
    Disjoint (block L (L a)) (block L (L b)) := by
  apply disjoint_left.mpr
  intro z u v
  apply out
  rw [mem_block]
  rcases mem_block.mp u with h|h <;> rcases mem_block.mp v with g|g
  · exact .inl (g.symm.trans h)
  · exact .inr (by rw [← h,g,other_other])
  · exact .inr (g.symm.trans h)
  · exact .inl (by simpa only [other_other] using congrArg other (g.symm.trans h))

theorem Profile.blocks (p : Profile A L) :
    ∃ K J, Square L K ∧ Square L J ∧ Disjoint (block L K) (block L J) ∧
      block L K ∪ block L J = triples L ∧ (triples L).card = 8 := by
  have size := p.size
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by omega)
  have k := mem_triple.mp i
  have r := p.sizes k (x := a) (mem_cls.mpr rfl)
  have small : (block L (L a)).card < (triples L).card := by rw [block_size]; omega
  obtain ⟨b,j,out⟩ := exists_mem_notMem_of_card_lt_card small
  have l := mem_triple.mp j
  have s := p.sizes l (x := b) (mem_cls.mpr rfl)
  have dis := block_disjoint out
  have sub := union_subset (block_sub (L := L) k) (block_sub (L := L) l)
  have eq := card_union_of_disjoint dis
  rw [block_size,block_size] at eq
  have le := card_le_card sub
  exact ⟨L a,L b,⟨k,by omega,by omega⟩,⟨l,by omega,by omega⟩,dis,
    eq_of_subset_of_card_le sub (by omega),by omega⟩

end Erdos151.MarkSums.TripleBlocks
