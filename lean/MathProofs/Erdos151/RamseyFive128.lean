import MathProofs.Erdos151.RamseyFive128Gain
import MathProofs.Erdos151.RamseyFive128Rows
import MathProofs.Erdos151.RamseyFiveCost
import MathProofs.Erdos151.RamseyTallPairs

/-! Reserve the row of the only private group of size three.
The resulting blank mass forces the matching case. Its row lengths
allow all fifteen restorations without the possible loss at order 26. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem blank_four (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 5) (p : (once L).card = 23) : mass A (blank L) = 4 := by
  obtain ⟨a,u⟩ := h.short_group p
  have each (b) (i : b ∈ univ.erase a) : 6 ≤ links A (blank L) (group L b) := by
    have := h.full_contacts (u.2 b (mem_erase.mp i).1)
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at total
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at low
  change 4 ≤ mass A (blank L) at low
  obtain ⟨_,even⟩ := mass_even A (blank L)
  have := h.reserved c a
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude40 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 256) (t : (blank L).card = 5) (p : (once L).card = 23)
    (s : (∑ x, (L x).card) = 40) : False := by
  have h := of_layer g ok
  have blanks := blank_four h (covers_blanks ok) t p
  have ledger := exact_ledger h
  have balance := blank_load_sum g.graph L
  have fee := gain_fee h
  have first := sum_nine_through41 ok g long (by omega)
  have need : 4 + 2*(blankLoad g.graph L + gains g.graph L) ≤
      weighted g.graph (fun z => extra (L z).card) := by omega
  obtain ⟨gain_bound,small⟩ := small_labels h m t p s need
  obtain ⟨cap,rows⟩ := short_rows h t p s small (by omega)
  have tight := sum_nine_with g L (fun _ => 0) (by
    intro K i
    obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_powersetCard.mp i).2
    exact ordered_floor ok g ⟨a,b,ne,lab,rows b⟩)
  simp only [sum_const_zero,add_zero] at tight
  omega

end Erdos151.MarkSums.Five128
