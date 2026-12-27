import MathProofs.Erdos151.RamseyTripleSpare
import MathProofs.Erdos151.RamseySideCover

/-! With no isolated edge, every nonempty complementary block has at
least three vertices. Eight triples then occupy at most two blocks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {x : Point}

theorem self_block (L : Point → Label) (x : Point) : x ∈ block L (L x) :=
  mem_block.mpr (.inl rfl)

theorem Paired.block_lower (p : Paired A L) (i : x ∈ triples L) :
    1 ≤ (cls L (L x)).card ∧ 1 ≤ (cls L (other (L x))).card ∧
      3 ≤ (block L (L x)).card := by
  have k := mem_triple.mp i
  have a : x ∈ cls L (L x) := mem_cls.mpr rfl
  obtain ⟨y,m⟩ := p.hit x (by omega)
  obtain ⟨j,e⟩ := mem_neighbors.mp m
  have sub := opposite_class p.rows k a
  have right := sub m
  have back := opposite_class p.rows (other_three k) right
  rw [other_other] at back
  have := card_le_card sub
  have := card_le_card back
  have := p.edge x i y j e
  have := card_pos.mpr (show (cls L (L x)).Nonempty from ⟨x,a⟩)
  have := card_pos.mpr (show (cls L (other (L x))).Nonempty from ⟨y,right⟩)
  rw [block_size]
  omega

structure BothSides (L : Point → Label) (K : Label) : Prop where
  three : K.card = 3
  left : 1 ≤ (cls L K).card ∧ (cls L K).card ≤ 4
  right : 1 ≤ (cls L (other K)).card ∧ (cls L (other K)).card ≤ 4

private theorem Paired.not_one (p : Paired A L) (floor : 39 ≤ ∑ x, (L x).card)
    (k : K.card = 3) : ¬ triples L ⊆ block L K := by
  intro sub
  have side (z) (_ : z ∉ (∅ : Finset Point)) : OnSide (L z) K := by
    by_cases one : (L z).card ≤ 1
    · exact side_small K one
    obtain ⟨y,i⟩ := p.hit z (by omega)
    exact side_opposite p.rows (mem_neighbors.mp i).2 (sub (mem_neighbors.mp i).1)
  have := one_partition p.rows k ∅ side (by simp)
  rw [card_empty] at this
  omega

theorem Paired.partitions (p : Paired A L) (floor : 39 ≤ ∑ x, (L x).card) :
    ∃ K J, BothSides L K ∧ BothSides L J ∧ Disjoint (block L K) (block L J) ∧
      block L K ∪ block L J = triples L := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size] <;> decide)
  have k := mem_triple.mp i
  obtain ⟨b,j,out⟩ := not_subset.mp (p.not_one floor k)
  have l := mem_triple.mp j
  have dis := block_disjoint out
  have sub := union_subset (block_sub (L := L) k) (block_sub (L := L) l)
  have count := card_union_of_disjoint dis
  have first := p.block_lower i
  have second := p.block_lower j
  have size := p.size
  have cover : triples L ⊆ block L (L a) ∪ block L (L b) := by
    by_contra bad
    obtain ⟨c,m,no⟩ := not_subset.mp bad
    have sep := disjoint_union_left.mpr
      ⟨block_disjoint (fun u => no (mem_union_left _ u) : c ∉ block L (L a)),
       block_disjoint (fun u => no (mem_union_right _ u) : c ∉ block L (L b))⟩
    have all := card_le_card (union_subset sub (block_sub (mem_triple.mp m)))
    rw [card_union_of_disjoint sep] at all
    have := p.block_lower m
    omega
  have eq := Subset.antisymm sub cover
  rw [eq,block_size,block_size] at count
  rw [block_size] at first second
  exact ⟨L a,L b,⟨k,by omega,by omega⟩,⟨l,by omega,by omega⟩,dis,eq⟩

end Erdos151.MarkSums.TripleBlocks
