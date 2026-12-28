import MathProofs.Erdos151.RamseyLowLimits
import MathProofs.Erdos151.RamseyMissedRows
import MathProofs.Erdos151.RamseyForkPairs

/-! At 127 edges, seven triples, at least three doubles and 47 or
more incidences only the three-double fork with two pairs remains. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem fork47 {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 254)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75)
    (few : (blank L).card + (once L).card ≤ 24) (high : 47 ≤ ∑ z, (L z).card) :
    (blank L).card = 4 ∧ (once L).card = 20 ∧ (∑ z, (L z).card) = 47 ∧
    (twice L).card = 3 ∧ ∃ x, ForkPairs g.graph L x := by
  have h := of_layer g ok
  obtain ⟨size,small⟩ := seven_triples h (by omega) (by omega) excess
  have p : Seven127 g.graph L := ⟨h,m,size,small⟩
  have := double_count L
  have many : 3 ≤ (twice L).card := by omega
  have hit (z) (big : 2 ≤ (L z).card) : (neighborsIn g.graph (triples L) z).Nonempty := by
    by_contra miss
    by_cases two : (L z).card = 2
    · have := p.double_limit (by omega) two miss
      omega
    have i : z ∈ triples L := mem_triple.mpr (by have := small z; omega)
    have := p.missed_limit many i miss
    omega
  obtain ⟨x,f⟩ := (split_seven ok g size (by omega) hit).fork
  have limit := p.fork_limit many f
  have enough : 24 ≤ (blank L).card + (once L).card := by
    by_contra! low
    have := (four_pass ok g (by omega) m excess (by omega)).1
    omega
  refine ⟨?_,?_,?_,?_,x,p.fork_pairs many f⟩ <;> omega

def forkPairLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  lowLimits A L m t p s ∧ (m = 254 → s+2*t+p = 75 → t+p ≤ 24 → 47 ≤ s →
    t = 4 ∧ p = 20 ∧ s = 47 ∧ (twice L).card = 3 ∧ ∃ x, ForkPairs A L x)

def SparseAfterForkPairLimits : Prop := SparseWithLayer forkPairLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterForkPairLimits.reduce (test : SparseAfterForkPairLimits) :
    SparseAfterLowLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    let g := residual_of_layer ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m
    exact fork47 ok g (g.mass_eq.trans m)

end MarkSums
open MarkSums

theorem bound_from_fork_pair_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterForkPairLimits)
    (first : EndpointTest 131 reach131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_low_limits G hk n h short (SparseAfterForkPairLimits.reduce sparse) first second

end Erdos151
