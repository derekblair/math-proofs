import MathProofs.Erdos151.RamseyCutSmallBlock

/-! If another triple loses two neighbors when x is deleted,
every triple in a third block loses none. The third block would
be a square with four extremal cuts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks.CutMissTriple
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y a : Point}

set_option maxHeartbeats 800000 in
private theorem no_silent_block (p : Seven127 A L) (five : (block L (L a)).card ≤ 5)
    (six_all : ∀ y ∈ triples L, (neighborsIn A univ y).card = 6)
    (i : a ∈ triples L)
    (zero : ∀ b ∈ block L (L a), (∑ w ∈ neighborsIn A univ b, spare A L w) = 0) :
    False := by
  let B := block L (L a)
  let U := triples L \ B
  have k := mem_triple.mp i
  have sub : B ⊆ triples L := block_sub k
  have eq (b) (j : b ∈ B) : neighborsIn A (triples L) b = neighborsIn A B b := by
    refine Subset.antisymm ?_ (filter_subset_filter _ sub)
    intro z m
    obtain ⟨t,e⟩ := mem_neighbors.mp m
    exact mem_neighbors.mpr ⟨on_block k t (side_opposite p.rows e.symm j),e⟩
  have inside (b) (j : b ∈ B) : 2 ≤ (neighborsIn A B b).card := by
    have need := spare_row p.rows p.edge b
    rw [zero b j,mem_triple.mp (sub j),eq b j] at need
    omega
  have nb : B.card = 4 := by
    have cap : B.card ≤ 4 := small_block p.rows i five inside
    have m : a ∈ B := self_block _ _
    obtain ⟨b,j⟩ := card_pos.mp (show 0 < (neighborsIn A B a).card by
      have := inside a m; omega)
    obtain ⟨v,e⟩ := mem_neighbors.mp j
    have dis : Disjoint (neighborsIn A B a) (neighborsIn A B b) :=
      disjoint_left.mpr fun z l r => p.rows.thin.tf (mem_univ a) (mem_univ b) (mem_univ z)
        e (mem_neighbors.mp l).2 (mem_neighbors.mp r).2
    have bound := card_le_card (union_subset (show neighborsIn A B a ⊆ B from filter_subset _ _)
      (show neighborsIn A B b ⊆ B from filter_subset _ _))
    rw [card_union_of_disjoint dis] at bound
    have := inside a m
    have := inside b v
    omega
  have nu : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset sub,p.size,nb]
  have apart (b) (m : b ∈ B) (u) (j : u ∈ U) : ¬ A.Adj b u := by
    intro e
    have t : u ∈ neighborsIn A (triples L) b := mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩
    rw [eq b m] at t
    exact (mem_sdiff.mp j).2 (mem_neighbors.mp t).1
  refine no_square p.rows.thin sdiff_disjoint nu nb
    (fun y j => six_all y (mem_sdiff.mp j).1) (fun b j => six_all b (sub j)) inside apart ?_
  intro b m
  have account := cut_account p.rows b
  rw [zero b m,eq b m,(square_opposite p.rows.thin nb inside m).1,
    six_all b (sub m),p.edge] at account
  omega

def NoCover (L : Point → Label) : Prop :=
  ∀ a ∈ triples L, ∀ b ∈ triples L, ¬ SideCover L (L a) (L b)

set_option maxHeartbeats 800000 in
theorem common_cap (p : Seven127 A L) (no_cover : NoCover L)
    (i : x ∈ triples L) (miss : ¬ (neighborsIn A (triples L) x).Nonempty)
    (j : y ∈ triples L) (ne : y ≠ x) :
    (label A univ x y).card ≤ 1 := by
  by_contra! many
  have k := mem_triple.mp i
  have big : 2 ≤ (L x).card := by omega
  have cut : mass A (dual A univ x) = 166 := by
    rcases p.miss_cut big miss with h|h
    · have := h.1; omega
    exact h.2.2
  have out : ∃ a ∈ triples L, a ∉ block L (L x) ∪ block L (L y) := by
    by_contra! inside
    have cover : SideCover L (L x) (L y) := by
      intro z
      by_cases low : (L z).card ≤ 1
      · exact .inl (side_small _ low)
      by_cases two : (L z).card = 2
      · exact .inl (.inr (near_triple p.rows (p.second i miss two).1))
      have t : z ∈ triples L := mem_triple.mpr (by have := p.small z; omega)
      exact (mem_union.mp (inside z t)).imp side_of_block side_of_block
    exact no_cover x i y j cover
  obtain ⟨a,t,away⟩ := out
  have all (z) (m : z ∈ triples L) := six p big miss m
  have xout : a ∉ block L (L x) := fun q => away (mem_union_left _ q)
  have yout : a ∉ block L (L y) := fun q => away (mem_union_right _ q)
  have bx : x ∉ block L (L a) := disjoint_left.mp (block_disjoint xout) (self_block _ _)
  have bny : y ∉ block L (L a) := disjoint_left.mp (block_disjoint yout) (self_block _ _)
  have five : (block L (L a)).card ≤ 5 := by
    have out : y ∉ insert x (block L (L a)) := fun m => (mem_insert.mp m).elim ne bny
    have bound := card_le_card (insert_subset j
      (insert_subset i (block_sub (L := L) (mem_triple.mp t))))
    rw [card_insert_of_notMem out,card_insert_of_notMem bx,p.size] at bound
    omega
  apply no_silent_block p five all t
  intro b v
  have m := block_sub (mem_triple.mp t) v
  have nx : b ≠ x := fun e => bx (e ▸ v)
  have ny : b ≠ y := fun e => bny (e ▸ v)
  have right : b ∉ block L (L y) := fun r => disjoint_left.mp (block_disjoint yout) r v
  have no (z) (q : z ∈ triples L) : ¬ A.Adj x z :=
    fun e => miss ⟨z,mem_neighbors.mpr ⟨q,e⟩⟩
  have apart : ¬ A.Adj y b :=
    fun e => right (on_block (mem_triple.mp j) m (.inr (near_triple p.rows e)))
  apply sum_eq_zero
  intro w u
  by_contra pos
  have bw := (mem_neighbors.mp u).2
  have wx : w ≠ x := fun e => no b m (e ▸ bw.symm)
  have xw := (p.exhaust big miss).2 w wx (Nat.pos_of_ne_zero pos)
  exact not_le.mpr many (at_most_one p.rows.thin cut (all x i) (all y j) (all b m)
    (no y j) (no b m) apart ne nx ny ⟨w,mem_label.mpr ⟨mem_univ _,xw,bw⟩⟩)

end Erdos151.MarkSums.TripleBlocks.CutMissTriple
