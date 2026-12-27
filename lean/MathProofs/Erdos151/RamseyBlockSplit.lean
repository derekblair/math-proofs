import MathProofs.Erdos151.RamseySmallBlock
import MathProofs.Erdos151.RamseyPairedBlocks

/-! A complementary block has no edges to the remaining triples.
Three nonempty parts of a seven-set, with no edges between parts,
cannot support six edges. Two parts of size at least two cannot
support seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

theorem block_split (h : Rows A L) (k : K.card = 3) (S : Finset Point)
    (sub : S ⊆ triples L) (inc : block L K ⊆ S) :
    mass A S = mass A (block L K) + mass A (S \ block L K) := by
  have none : links A (S \ block L K) (block L K) = 0 := by
    unfold links
    apply sum_eq_zero
    intro x i
    obtain ⟨m,out⟩ := mem_sdiff.mp i
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y j
    obtain ⟨u,e⟩ := mem_neighbors.mp j
    have at_y := mem_neighbors.mpr (show x ∈ triples L ∧ A.Adj y x from ⟨sub m,e.symm⟩)
    apply out
    rcases mem_union.mp u with a|a
    · exact mem_union_right _ (opposite_class h k a at_y)
    have v := opposite_class h (other_three k) a at_y
    rw [other_other] at v
    exact mem_union_left _ v
  have eq := links_join (G := A) (show Disjoint (S \ block L K) (block L K) from sdiff_disjoint)
  rw [sdiff_union_of_subset inc,none] at eq
  omega

theorem two_blocks (h : Rows A L) (size : (triples L).card = 7)
    (many : 12 ≤ mass A (triples L)) {a b : Point}
    (i : a ∈ triples L) (j : b ∈ triples L) (out : b ∉ block L (L a)) :
    block L (L a) ∪ block L (L b) = triples L := by
  let S := triples L \ block L (L a)
  let R := S \ block L (L b)
  have k := mem_triple.mp i
  have l := mem_triple.mp j
  have left := block_sub (L := L) k
  have right := block_sub (L := L) l
  have sep := block_disjoint out
  have inc : block L (L b) ⊆ S := fun _ m =>
    mem_sdiff.mpr ⟨right m,fun u => disjoint_left.mp sep u m⟩
  apply Subset.antisymm (union_subset left right)
  intro z t
  by_contra no
  have pos : 0 < R.card := card_pos.mpr ⟨z,mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨t,fun u => no (mem_union_left _ u)⟩,fun u => no (mem_union_right _ u)⟩⟩
  have rest : R.card + (block L (L b)).card = S.card := card_sdiff_add_card_eq_card inc
  have first : S.card + (block L (L a)).card = 7 := (card_sdiff_add_card_eq_card left).trans size
  have := card_pos.mpr (show (block L (L a)).Nonempty from ⟨a,self_block L a⟩)
  have := card_pos.mpr (show (block L (L b)).Nonempty from ⟨b,self_block L b⟩)
  have low : R ⊆ triples L := (show R ⊆ S from sdiff_subset).trans sdiff_subset
  have := small_block h left (by omega) (by omega)
  have := small_block h right (by omega) (by omega)
  have := small_block h low pos (by omega)
  have cut : mass A (triples L) = mass A (block L (L a)) + mass A S :=
    block_split h k _ (Subset.refl _) left
  have last : mass A S = mass A (block L (L b)) + mass A R :=
    block_split h l S sdiff_subset inc
  omega

theorem two_large_blocks (h : Rows A L) (size : (triples L).card = 7)
    (many : 14 ≤ mass A (triples L)) (k : K.card = 3) (j : J.card = 3)
    (dis : Disjoint (block L K) (block L J)) (full : block L K ∪ block L J = triples L)
    (left : 2 ≤ (block L K).card) (right : 2 ≤ (block L J).card) : False := by
  have eq := card_union_of_disjoint dis
  rw [full,size] at eq
  have cut := block_split h k (triples L) (Subset.refl _) (block_sub k)
  have rest : triples L \ block L K = block L J := by
    rw [← full]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun u => u.1.resolve_left u.2,fun m => ⟨.inr m,fun n => disjoint_left.mp dis n m⟩⟩
  rw [rest] at cut
  have := small_block h (block_sub (L := L) k) (by omega) (by omega)
  have := small_block h (block_sub (L := L) j) (by omega) (by omega)
  omega

end Erdos151.MarkSums.TripleBlocks
