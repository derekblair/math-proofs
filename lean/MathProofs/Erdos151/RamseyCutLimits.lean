import MathProofs.Erdos151.RamseyCutForkLimit
import MathProofs.Erdos151.RamseyCutMissDouble
import MathProofs.Erdos151.RamseyCutMissTripleTwo
import MathProofs.Erdos151.RamseyLeafExclusion

/-! With seven triples, at most one double survives from 128 edges
on. At 127 edges and at least forty incidences, two doubles require
a missed triple and at most 44 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

def Cut127 (A : SimpleGraph Point) (L : Point → Label) (t p s : ℕ) : Prop :=
  25 ≤ t+p ∧ (t+p = 25 → s ≤ 44) ∧
    (2 ≤ (twice L).card → (twice L).card = 2 ∧
      (∃ x ∈ triples L, ¬ (neighborsIn A (triples L) x).Nonempty) ∧
      ∀ x ∈ twice L, (neighborsIn A (triples L) x).Nonempty)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem cut127 (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254) (floor : 40 ≤ ∑ z, (L z).card)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) :
    Cut127 g.graph L (blank L).card (once L).card (∑ z, (L z).card) := by
  have h := of_layer g ok
  obtain ⟨size,small⟩ := seven_triples h m.ge (by omega) excess
  have p : Seven127 g.graph L := ⟨h,m,size,small⟩
  have := double_count L
  by_cases many : 2 ≤ (twice L).card
  · have hit (x) (two : (L x).card = 2) : (neighborsIn g.graph (triples L) x).Nonempty :=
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
    refine ⟨by omega,?_,fun _ => ⟨two,⟨x,i,miss⟩,fun z u => hit z (mem_filter.mp u).2⟩⟩
    intro eq
    by_contra! high
    have := p.two_cut_private two high i miss
    omega
  exact ⟨by omega,by omega,fun u => (many u).elim⟩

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

def cutLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  (leafLimits A L m t p s ∧ LeafBound A ∧ (m = 254 → t = 6 → p = 17 → s ≠ 46)) ∧
  (m = 254 → 40 ≤ s → s+2*t+p = 75 → Cut127 A L t p s) ∧
  (256 ≤ m → m ≤ 260 → s+2*t+p = 75 → 26 ≤ t+p) ∧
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
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_,?_⟩)
    · intro m
      exact cut127 ok g (g.mass_eq.trans m)
    · intro lo hi
      exact cut_dense ok g floor (lo.trans g.mass_eq.ge) (g.mass_eq.le.trans hi)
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
