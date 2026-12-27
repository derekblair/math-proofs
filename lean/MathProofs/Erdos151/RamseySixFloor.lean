import MathProofs.Erdos151.RamseySixBlanks39
import MathProofs.Erdos151.RamseyElevenWeight

/-! Every long layer with six or more blanks needs forty incidences.
The short and endpoint hypotheses are unchanged. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem long40_of_six (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : 6 ≤ (blank L).card) : 40 ≤ ∑ x, (L x).card := by
  by_cases many : 7 ≤ (blank L).card
  · exact long40_of_many long ok many
  have six : (blank L).card = 6 := by omega
  by_contra! small
  have s : (∑ x, (L x).card) = 39 := by have := long39 long ok; omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have charge : 8 + (∑ a, links g.graph (blank L) (row L a)) + blankLoad g.graph L +
      4*(∑ v, extraCost g.graph L v) ≤ weighted g.graph (fun v => extra (L v).card) := by
    have := loaded_ledger h
    have := charged_fee h
    have := sum_nine ok g long s.le
    omega
  apply eleven_weight h six (six_blanks39 long ok s six) s
  · have contacts := sum_le_sum (s := blank L) fun _ m => six_contacts c m
    rw [sum_const,smul_eq_mul,six,← row_contacts] at contacts
    omega
  intro y z ne two same
  have := repeat_cost h c six ne two same
  omega

def SparseAfterSixFloor : Prop :=
  SparseWithMass fun m t p s =>
    (fortyPass m t p s ∧ (m = 252 → s = 40 → 2*t+p ≤ 31)) ∧ (6 ≤ t → 40 ≤ s)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterSixFloor.reduce (test : SparseAfterSixFloor) : SparseAfterSixBlanks := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous.1,long40_of_six long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_six_floor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterSixFloor)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_blanks G hk n h short (SparseAfterSixFloor.reduce sparse) first second

end Erdos151
