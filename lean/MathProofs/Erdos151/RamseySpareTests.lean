import MathProofs.Erdos151.RamseyMissedDoubleLimit
import MathProofs.Erdos151.RamseyMissedTripleLimit
import MathProofs.Erdos151.RamseyRepeatTests

/-! With seven triples and at least two doubles at 127 edges the incidence
count is at most 47. At 47 only a fork or a missed triple
can remain. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def sparePass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  repeatPass A L m t p s ∧ (m = 254 → s+2*t+p = 75 → t+p ≤ 25 →
    s ≤ 47 ∧ (s = 47 → (∃ x, Fork A L x) ∨
      ∃ x ∈ triples L, ¬ (neighborsIn A (triples L) x).Nonempty))

def SparseAfterSpare : Prop := SparseWithLayer sparePass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSpare.reduce (test : SparseAfterSpare) : SparseAfterRepeat := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_⟩)
    intro m excess few
    let g := residual_of_layer ok
    have h := of_layer g ok
    have edge := g.mass_eq.trans m
    obtain ⟨size,small⟩ := seven_triples h (by omega) (by omega) excess
    have p : Seven127 g.graph L := ⟨h,edge,size,small⟩
    have count := double_count L
    have many : 2 ≤ (twice L).card := by omega
    by_cases low : (∑ z, (L z).card) ≤ 46
    · exact ⟨by omega,by intro; omega⟩
    by_cases hit : ∀ z, 2 ≤ (L z).card → (neighborsIn g.graph (triples L) z).Nonempty
    · obtain ⟨x,f⟩ := (split_seven ok g size floor hit).fork
      refine ⟨?_,fun _ => .inl ⟨x,f⟩⟩
      by_cases three : 3 ≤ (twice L).card
      · have := p.fork_limit three f
        omega
      have := f.two_limit many
      omega
    obtain ⟨x,fail⟩ := not_forall.mp hit
    have big : 2 ≤ (L x).card := by
      by_contra no
      exact fail (fun u => (no u).elim)
    have miss : ¬ (neighborsIn g.graph (triples L) x).Nonempty := fun u => fail (fun _ => u)
    have k : x ∈ triples L := by
      have ne : (L x).card ≠ 2 := fun two => low (p.double_limit many two miss)
      exact mem_triple.mpr (by have := small x; omega)
    refine ⟨?_,fun _ => .inr ⟨x,k,miss⟩⟩
    by_cases three : 3 ≤ (twice L).card
    · obtain ⟨a,b,c,d,_,cover⟩ := p.centers three (by omega) big miss
      have limit := two_partitions_on (S := univ \ {x}) h
        (fun z i => cover z (fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e)))
        (mem_triple.mp c.mem) (mem_triple.mp d.mem)
      have sum := sum_sdiff (f := fun z => (L z).card) (subset_univ {x})
      rw [sum_singleton,mem_triple.mp k] at sum
      omega
    by_contra! large
    exact (not_le.mpr large) (p.triple_limit many (by omega) k miss)

end MarkSums
open MarkSums

theorem bound_from_spare {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSpare)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_repeat G hk n h short (SparseAfterSpare.reduce sparse) first second

end Erdos151
