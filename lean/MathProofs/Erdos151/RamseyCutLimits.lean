import MathProofs.Erdos151.RamseyCutForkLimit
import MathProofs.Erdos151.RamseyCutMissDouble
import MathProofs.Erdos151.RamseyCutMissTripleLayer
import MathProofs.Erdos151.RamseyLeafExclusion

/-! At excess seven, at most one double survives from 127 edges on.
Two doubles would force at least 42 incidences by the blank bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem cut127 (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (floor : 40 ≤ ∑ z, (L z).card)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) :
    26 ≤ (blank L).card + (once L).card := by
  have h := of_layer g ok
  obtain ⟨size,small⟩ := seven_triples h m.ge (by omega) excess
  have p : Seven127 g.graph L := ⟨h,m,size,small⟩
  have := double_count L
  by_contra! few
  have many : 2 ≤ (twice L).card := by omega
  have hit (x) (two : (L x).card = 2) : (neighborsIn g.graph (triples L) x).Nonempty :=
    Classical.byContradiction (p.no_cut_missed_double many floor two)
  obtain ⟨x,i,miss⟩ : ∃ x ∈ triples L, ¬ (neighborsIn g.graph (triples L) x).Nonempty := by
    by_contra! all
    have full (z) (big : 2 ≤ (L z).card) : (neighborsIn g.graph (triples L) z).Nonempty := by
      by_cases two : (L z).card = 2
      · exact hit z two
      exact all z (mem_triple.mpr (by have := small z; omega))
    obtain ⟨a,f⟩ := (split_seven ok g size (by omega) full).fork
    have := f.cut_limit m.ge
    omega
  have two : (twice L).card = 2 := by
    by_contra ne
    exact p.no_cut_missed_triple (by omega) floor i miss
  exact no_two_cut_layer ok g p two floor i miss

set_option synthInstance.maxSize 2048 in
theorem cut_dense (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (floor : 39 ≤ ∑ z, (L z).card)
    (lo : 256 ≤ mass g.graph univ) (hi : mass g.graph univ ≤ 260)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) :
    26 ≤ (blank L).card + (once L).card := by
  obtain ⟨a,f⟩ := dense_fork ok g floor lo hi excess
  have := f.cut_limit (by omega)
  have := double_count L
  omega

set_option synthInstance.maxSize 2048 in
/-- The two numerical bounds alone force enough incidences for the
path argument and leave only the two edge counts 127 and 128. -/
theorem cut_seven (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X) (lo : 254 ≤ mass g.graph univ)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) :
    26 ≤ (blank L).card + (once L).card := by
  by_contra! few
  have h := of_layer g ok
  have := h.blanks.excludes (ramsey_four _)
  have := h.budget
  have floor : 42 ≤ ∑ z, (L z).card := by omega
  have top : mass g.graph univ ≤ 256 := by omega
  obtain ⟨e,m⟩ := mass_even g.graph univ
  by_cases eq : e = 127
  · exact not_le.mpr few (cut127 ok g (by omega) (by omega) excess)
  exact not_le.mpr few (cut_dense ok g (by omega) (by omega) (by omega) excess)

def cutLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  (leafLimits A L m t p s ∧ LeafBound A ∧ (m = 254 → t = 6 → p = 17 → s ≠ 46)) ∧
  (254 ≤ m → s+2*t+p = 75 → 26 ≤ t+p) ∧
  (∀ y : Point, (neighborsIn A univ y).card = 6 → mass A (dual A univ y) = 166 →
    ∀ z ∈ dual A univ y, (neighborsIn A (dual A univ y) z).card ≤ 4 →
      ∀ x ∈ dual A (dual A univ y) z, 6 ≤ (neighborsIn A (dual A univ y) x).card)

def SparseAfterCuts : Prop := SparseWithLayer cutLimits

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem SparseAfterCuts.reduce (test : SparseAfterCuts) : SparseWithoutLeaves := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro lo
      exact cut_seven ok g (lo.trans g.mass_eq.ge)
    intro y d m z i small x j
    change (neighborsIn g.graph univ y).card = 6 at d
    have n := dual_size (G := g.graph) (mem_univ y)
    rw [card_univ,Fintype.card_fin] at n
    exact ((of_layer g ok).thin.away (mem_univ y)).low83 (by omega) m i small j

end MarkSums
open MarkSums

theorem bound_from_cut_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterCuts)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_leaf_exclusion G hk n h short (SparseAfterCuts.reduce sparse) first second

end Erdos151
