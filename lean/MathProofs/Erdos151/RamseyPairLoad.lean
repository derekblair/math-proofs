import MathProofs.Erdos151.RamseyFiveContacts
import MathProofs.Erdos151.RamseyLowLoad

/-! Five blanks and 22 singleton labels require a weighted edge sum
of at least 22. The pair deletion bound limits the sum to 21. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem no_five22 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (m : (∑ x, (X x).card) = 262)
    (t : (blank L).card = 5) (p : (once L).card = 22) (s : (∑ x, (L x).card) = 39) :
    False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have upper := low_load22 h t p s
  have fee := nine_vertex h (r := 10) fun _ => Or.inl rfl
  have edge := five_charge h (covers_blanks ok) t
  have lines := sum_nine ok g long s.le
  rw [g.mass_eq,m,t,p,s] at fee
  rw [g.mass_eq,m,p] at edge
  omega

def pairLoad131 := load131.filter fun z => decide (z ≠ (5,22,39))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pair_load_size : pairLoad131.length = 31 ∧ pairLoad131.Nodup := by decide +kernel

theorem listed_pair_load (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ pairLoad131 := by
  refine List.mem_filter.mpr ⟨listed_load131 m long ok,decide_eq_true ?_⟩
  intro eq
  exact no_five22 long ok m (congrArg Prod.fst eq)
    (congrArg Prod.fst (congrArg Prod.snd eq)) (congrArg Prod.snd (congrArg Prod.snd eq))

theorem reduce_pair_load (test : EndpointTest 131 pairLoad131) : EndpointTest 131 load131 := by
  intro X r out L inv _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv (listed_pair_load (le_antisymm r.upper r.lower) long ok))

end MarkSums

open MarkSums

theorem bound_from_pair_load_tests {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : DeepSparse) (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_load_tests G hk n h short sparse (reduce_pair_load first) second

end Erdos151
