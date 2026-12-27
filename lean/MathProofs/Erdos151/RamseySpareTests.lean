import MathProofs.Erdos151.RamseyForkBalance
import MathProofs.Erdos151.RamseyRepeatTests

/-! With three or more doubles at 127 edges the incidence
count is at most 47. Above 46 only a fork or a missed triple
can remain. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def sparePass (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  repeatPass A L m t p s ∧ (m = 254 → s+2*t+p = 75 → t+p ≤ 24 →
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
    have many : 3 ≤ (twice L).card := by omega
    by_cases hit : ∀ z, 2 ≤ (L z).card → (neighborsIn g.graph (triples L) z).Nonempty
    · obtain ⟨x,f⟩ := (split_seven ok g size floor hit).fork
      have := p.fork_limit many f
      exact ⟨by omega,fun _ => .inl ⟨x,f⟩⟩
    push Not at hit
    obtain ⟨x,big,miss⟩ := hit
    by_cases low : (∑ z, (L z).card) ≤ 46
    · exact ⟨by omega,by intro; omega⟩
    obtain ⟨a,b,c,d,_,cover⟩ := p.centers many (by omega) big miss
    have limit := two_partitions_on (S := univ \ {x}) h
      (fun z i => cover z (fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e)))
      (mem_triple.mp c.mem) (mem_triple.mp d.mem)
    have sum := sum_sdiff (f := fun z => (L z).card) (subset_univ {x})
    rw [sum_singleton] at sum
    have := small x
    exact ⟨by omega,fun _ => .inr ⟨x,mem_triple.mpr (by omega),miss⟩⟩

end MarkSums
open MarkSums

theorem bound_from_spare {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSpare)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_repeat G hk n h short (SparseAfterSpare.reduce sparse) first second

end Erdos151
