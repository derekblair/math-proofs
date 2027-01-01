import MathProofs.Erdos151.RamseyBlankLimits
import MathProofs.Erdos151.RamseyEight128
import MathProofs.Erdos151.RamseySix41
import MathProofs.Erdos151.RamseySixPairs
import MathProofs.Erdos151.RamseySevenExcess
import MathProofs.Erdos151.RamseySevenDense

/-! At 128 edges five or more blanks require forty incidences.
Throughout the sparse interval six blanks allow at most twenty
private vertices. Keep the actual degree and weight restrictions
on the two-triple profile even when the counts still pass. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem five128_floor (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 256) (many : 5 ≤ (blank L).card) :
    40 ≤ ∑ x, (L x).card := by
  by_cases six : 6 ≤ (blank L).card
  · exact long40_of_six long ok six
  by_contra! low
  have s : (∑ x, (L x).card) = 39 := by have := long39 long ok; omega
  have t : (blank L).card = 5 := by omega
  let g := residual_of_layer ok
  exact Eight128.exclude39 long ok g (g.mass_eq.trans m) t
    (five39_limit long ok m.le s t) s

theorem SixBlanks.only_triples {A : SimpleGraph Point} (b : SixBudget A L)
    (lo : 252 ≤ mass A univ) (hi : mass A univ ≤ 260) :
    (∑ x, (L x).card) = 42 := by
  have empty : (twice L).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun _ i => SixBlanks.excludeDouble b i
  have eq := exact_doubles b.toRows
  rw [b.six,b.count,empty] at eq
  have cost := quad_charge b.toRows (by omega)
  rw [b.six,b.count] at cost
  by_cases q : (quads L).card = 0
  · omega
  have := Nat.mul_le_mul_right (264 - mass A univ) (show 1 ≤ (quads L).card by omega)
  omega

set_option synthInstance.maxSize 2048 in
theorem six_private_limit (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 126 130 X) (t : (blank L).card = 6) : (once L).card ≤ 20 := by
  by_contra! large
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have p : (once L).card = 21 := by have := (h.reserve_caps c).1 t; omega
  have b : SixBudget g.graph L := ⟨h,c,t,p⟩
  have lo : 252 ≤ mass g.graph univ := by rw [g.mass_eq]; exact r.lower
  have hi : mass g.graph univ ≤ 260 := by rw [g.mass_eq]; exact r.upper
  have s := SixBlanks.only_triples b lo hi
  have excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 75 := by omega
  by_cases first : mass g.graph univ = 252
  · have prof := seven_excess h first excess
    have lim := sum_le_sum (s := triples L) fun x i => SixBlanks.triple_limit b x i
    rw [sum_const,smul_eq_mul,mul_one,prof.size] at lim
    change mass g.graph (triples L) ≤ 7 at lim
    have := prof.twelve
    omega
  by_cases second : mass g.graph univ = 254
  · exact SixBlanks.exclude42 ok g b second s
  obtain ⟨_,even⟩ := mass_even g.graph univ
  obtain ⟨seven,hit⟩ := seven_dense h (by omega) hi excess
  have unit (x) (m : x ∈ triples L) : (neighborsIn g.graph (triples L) x).card = 1 := by
    have := card_pos.mpr (hit x (by rw [TripleBlocks.mem_triple.mp m]; decide))
    have := SixBlanks.triple_limit b x m
    omega
  have odd : mass g.graph (triples L) = 7 := by
    rw [mass,sum_congr rfl unit,sum_const,smul_eq_mul,mul_one,seven]
  obtain ⟨_,evenT⟩ := mass_even g.graph (triples L)
  omega

def contactLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  blankLimits A L m t p s ∧ (m = 256 → 5 ≤ t → 40 ≤ s) ∧ (t = 6 → p ≤ 20) ∧
    (t = 5 → p = 21 → s = 39 → SixPairs.Tight A L)

def SparseAfterContactLimits : Prop := SparseWithLayer contactLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterContactLimits.reduce (test : SparseAfterContactLimits) :
    SparseAfterBlankLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five128_floor long ok,six_private_limit ok r,
        SixPairs.tight39 long ok (residual_of_layer ok)⟩)

end MarkSums
open MarkSums

theorem bound_from_contact_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterContactLimits)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_blank_limits G hk n h short (SparseAfterContactLimits.reduce sparse) first second

end Erdos151
