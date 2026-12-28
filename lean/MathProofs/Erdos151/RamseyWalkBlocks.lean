import MathProofs.Erdos151.RamseyWalkMisses
import MathProofs.Erdos151.RamseyWalkPartition

/-! The five triples span at least three edges. Thus two complementary
blocks suffice. If a double misses the triples, at least four edges
are needed, so a split has a block of four spanning a square. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Point}

theorem six (p : Five A L) : 6 ≤ mass A (triples L) := by
  obtain ⟨_,even⟩ := mass_even A (triples L)
  rcases p.distribution with n|q
  · have := p.budget
    omega
  obtain ⟨y,i,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (triples L).card < (sixes A).card by rw [p.size,q.six]; decide)
  have eq : triples L = (sixes A).erase y := by
    apply eq_of_subset_of_card_le
    · intro z j
      exact mem_erase.mpr ⟨fun e => out (e ▸ j),p.sub j⟩
    rw [card_erase_of_mem i,q.six,p.size] <;> omega
  have cut := mass_erase A i
  have same : @Finset.erase Point (fun u v => Classical.propDecidable (u = v))
      (sixes A) y = (sixes A).erase y := by ext; simp only [mem_erase]
  rw [same,← eq] at cut
  have := q.at_six i
  have := q.twelve
  omega

theorem four_edges (p : Five A L) (i : Miss A L a) : 8 ≤ mass A (triples L) := by
  have := p.budget
  obtain ⟨_,even⟩ := mass_even A (triples L)
  rcases p.distribution with n|q
  · have t := p.missed_cost (C := {a}) (by
      intro y j
      rw [mem_singleton.mp j]
      exact i)
    have cap := LowPairs.mass_bound p.rows.thin.tf {a}
    rw [card_singleton] at cap t
    omega
  have := p.balanced_miss q i
  have := q.six
  omega

theorem two (p : Five A L) (i : a ∈ triples L) (j : b ∈ triples L)
    (out : b ∉ block L (L a)) :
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
  have first : S.card + (block L (L a)).card = 5 := (card_sdiff_add_card_eq_card left).trans p.size
  have := card_pos.mpr (show (block L (L a)).Nonempty from ⟨a,self_block L a⟩)
  have := card_pos.mpr (show (block L (L b)).Nonempty from ⟨b,self_block L b⟩)
  have low : R ⊆ triples L := (show R ⊆ S from sdiff_subset).trans sdiff_subset
  have := small_block p.rows left (by omega) (by omega)
  have := small_block p.rows right (by omega) (by omega)
  have := small_block p.rows low pos (by omega)
  have cut : mass A (triples L) = mass A (block L (L a)) + mass A S :=
    block_split p.rows k _ (Subset.refl _) left
  have last : mass A S = mass A (block L (L b)) + mass A R :=
    block_split p.rows l S sdiff_subset inc
  have := p.six
  omega

end Erdos151.MarkSums.WalkDeficit.Five
