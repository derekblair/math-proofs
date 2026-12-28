import MathProofs.Erdos151.RamseyFive129Gain
import MathProofs.Erdos151.RamseyFiveDoubleContacts
import MathProofs.Erdos151.RamseyFive129Quad
import MathProofs.Erdos151.RamseyFive128

/-! A matching on five triples gives ordered weight at most 28.
The resulting gain bound limits the double to two contacts,
giving weight at most 24 against a required 26. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five129
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem exclude40 (h : Rows A L) (m : mass A univ = 258)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ z, (L z).card) = 40)
    (need : 4 + 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card)) :
    False := by
  have doubles := exact_doubles h
  have deg := matching h t p (card_pos.mp (by omega))
  have small := no_quad h m t p s deg need
  have five : (triples L).card = 5 := by have := count_triples small; omega
  have := SixBlanks.count_large h
  obtain ⟨d,one⟩ := card_eq_one.mp (show (twice L).card = 1 by omega)
  let U := supportOf fun z => extra (L z).card
  have eq : U \ triples L = {d} := by
    rw [← one]
    ext z
    have := small z
    simp only [U,supportOf,extra,mem_sdiff,mem_filter,mem_univ,true_and,mem_triple,twice]
    omega
  have sub := triple_support L
  have part := links_split (G := A) (U := triples L)
    (show Disjoint (U \ triples L) (triples L) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self,eq,links_flip A (triples L) {d}] at part
  have single : links A {d} (triples L) = (neighborsIn A (triples L) d).card :=
    by rw [links,sum_singleton]
  rw [single] at part
  have zero : mass A {d} = 0 := links_independent (ActiveCuts.one_independent A d)
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub
    (triple_shape small)
  rw [Heavy.restrict_total,part,eq,zero] at split
  have cap := sum_le_sum deg
  rw [sum_const,smul_eq_mul,five] at cap
  change mass A (triples L) ≤ 5*1 at cap
  obtain ⟨_,even⟩ := mass_even A (triples L)
  have miss := TripleWalks.missed_ends h.thin.tf deg d
  have := card_le_card (show neighborsIn A (triples L) d ⊆ triples L from filter_subset _ _)
  have cheap : gains A L ≤ 12 := by omega
  obtain ⟨cost,limit⟩ := close_double h m five small one deg cheap
  omega

set_option synthInstance.maxSize 2048 in
theorem private40 {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 258) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) = 40) : (once L).card ≤ 22 := by
  by_contra! many
  let g := residual_of_layer ok
  have h := of_layer g ok
  have p : (once L).card = 23 := by have := five_private long ok t; omega
  have blanks := Five128.blank_four h (covers_blanks ok) t p
  have ledger := exact_ledger h
  have balance := blank_load_sum g.graph L
  have fee := gain_fee h
  have first := sum_nine_through41 ok g long (by omega)
  exact exclude40 h (g.mass_eq.trans m) t p s (by omega)

end Erdos151.MarkSums.Five129
