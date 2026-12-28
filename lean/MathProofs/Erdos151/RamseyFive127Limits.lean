import MathProofs.Erdos151.RamseyForkPairLimits
import MathProofs.Erdos151.RamseyFive127Weight
import MathProofs.Erdos151.RamseyFive128

/-! The gain and ordered weight bounds exclude 23 private vertices
at 127 edges, five blanks and 41 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

set_option synthInstance.maxSize 2048 in
theorem five127_private {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) = 41) : (once L).card ≤ 22 := by
  by_contra! large
  let g := residual_of_layer ok
  have h := of_layer g ok
  have edge := g.mass_eq.trans m
  have p : (once L).card = 23 := by have := five_private long ok t; omega
  have need : 2*(blankLoad g.graph L + gains g.graph L) ≤
      weighted g.graph (fun z => extra (L z).card) + 24 := by
    have := Five128.blank_four h (covers_blanks ok) t p
    have := exact_ledger h
    have := blank_load_sum g.graph L
    have := gain_fee h
    have := sum_nine_through41 ok g long s.le
    omega
  obtain ⟨price,few⟩ := Five127.lower h edge t p s
  obtain ⟨cap,matching⟩ := Five127.upper h edge t p s
  by_cases light : blankLoad g.graph L < 6
  · have := Five127.light_fives h edge t p s light
    have := matching light
    omega
  omega

def five127Limits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  forkPairLimits A L m t p s ∧ (m = 254 → t = 5 → s = 41 → p ≤ 22)

def SparseAfterFive127Limits : Prop := SparseWithLayer five127Limits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFive127Limits.reduce (test : SparseAfterFive127Limits) :
    SparseAfterForkPairLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five127_private long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_five127_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFive127Limits)
    (first : EndpointTest 131 reach131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_fork_pair_limits G hk n h short (SparseAfterFive127Limits.reduce sparse) first second

end Erdos151
