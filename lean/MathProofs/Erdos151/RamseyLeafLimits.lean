import MathProofs.Erdos151.RamseyLeafReduction
import MathProofs.Erdos151.RamseyLeafBound
import MathProofs.Erdos151.RamseyTwinSquare
import MathProofs.Erdos151.RamseyTwinFork
import MathProofs.Erdos151.RamseySixTightLimits

/-! The two-leaf condition is a necessary condition on the sparse
layer. Discharging the separate finite obstruction would remove
the last four-double case at excess seven and 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def LeafWitness (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  TwinSquare A L ∧ ∃ x a b, MissedPair A L x a b ∧
    (∃ r s : Fin 6, r ≠ s ∧ (∀ d ∈ twice L, d ≠ x → L d = {r,s}) ∧ PrivateCounts L a r s) ∧
    ∃ y ∈ neighborsIn A (triples L) a, ∃ z ∈ neighborsIn A (triples L) a, y ≠ z ∧
      LeafRows A (dual A (dual A univ y) z) x

theorem leaf_witness {A : SimpleGraph Point} {L : Point → Label}
    (cut : ElevenCut A L) (edge : mass A univ = 254) (total : (once L).card = 17) :
    LeafWitness A L := by
  refine ⟨cut.twin_square edge,?_⟩
  obtain ⟨x,a,b,q,r,s,ne,same,cross,short,long,_⟩ := cut
  obtain ⟨y,i,z,j,diff⟩ := one_lt_card.mp q.first.deg
  exact ⟨x,a,b,q,⟨r,s,ne,same,q.private_counts total ne same cross short long⟩,
    y,i,z,j,diff,q.leaf_rows edge i j diff⟩

set_option synthInstance.maxSize 2048 in
theorem leaf127 {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (t : (blank L).card = 6) (p : (once L).card = 17)
    (s : (∑ z, (L z).card) = 46) : LeafWitness g.graph L := by
  have excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75 := by omega
  have few : (blank L).card + (once L).card ≤ 23 := by omega
  obtain ⟨ceiling,no,miss⟩ := four_pass ok g (by omega) m excess few
  obtain ⟨x,i,absent⟩ := miss (by omega)
  have data := four_doubles (of_layer g ok) m excess few
  obtain ⟨a,b,q⟩ := data.missed_pair ok no (by omega) (x := x) (mem_filter.mp i).2 absent
  exact leaf_witness (q.eleven ok g m ceiling (by omega)).2 m p

set_option synthInstance.maxSize 2048 in
theorem leaf128 {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (floor : 39 ≤ ∑ z, (L z).card) (m : mass g.graph univ = 256)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75)
    (few : (blank L).card + (once L).card = 25) : TwinFork g.graph L := by
  obtain ⟨x,q⟩ := dense_fork ok g floor m.ge (by omega) excess
  have h := q.split.rows
  have cost := sum_le_sum (s := twice L) fun z i => double_spare h (z := z) (mem_filter.mp i).2
  rw [sum_const,smul_eq_mul,mul_one] at cost
  have := cost.trans (sum_le_sum_of_subset (f := spare g.graph L) (subset_univ _))
  have := spare_total h
  have := q.split.size
  have := double_count L
  exact q.twin_fork m (by omega)

def leafLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  sixTightLimits A L m t p s ∧
    (m = 256 → s+2*t+p = 75 → t+p = 25 → TwinFork A L) ∧
    (m = 254 → t = 6 → p = 17 → s = 46 → LeafWitness A L)

def SparseAfterLeaves : Prop := SparseWithLayer leafLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterLeaves.reduce (test : SparseAfterLeaves) : SparseAfterSixTight := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro m
      exact leaf128 ok g floor (g.mass_eq.trans m)
    intro m
    exact leaf127 ok g (g.mass_eq.trans m)

def SparseWithoutLeaves : Prop := SparseWithLayer fun A L m t p s =>
  leafLimits A L m t p s ∧ LeafBound A ∧ (m = 254 → t = 6 → p = 17 → s ≠ 46)

set_option synthInstance.maxSize 2048 in
theorem SparseWithoutLeaves.reduce (test : SparseWithoutLeaves) (finite : NoLeafRows) :
    SparseAfterLeaves := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := of_layer (residual_of_layer ok) ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,finite.bound h.thin,?_⟩)
    intro m t p s
    obtain ⟨_,x,a,b,_,_,y,_,z,_,_,rows⟩ := previous.2.2 m t p s
    exact finite rows

end MarkSums
open MarkSums

theorem bound_from_leaf_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterLeaves)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_tight_limits G hk n h short (SparseAfterLeaves.reduce sparse) first second

end Erdos151
