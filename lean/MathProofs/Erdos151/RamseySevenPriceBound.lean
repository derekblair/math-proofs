import MathProofs.Erdos151.RamseySevenPriceEdges
import MathProofs.Erdos151.RamseyOutsideIncidence
import MathProofs.Erdos151.RamseyLowLoad

/-! The first price table forces nine degree-seven doubles. For
nine through thirteen the second table requires more edges on
these doubles than the outside incidence bound allows. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SevenPrices
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem blank_cap (h : Rows A L) (t : (blank L).card = 7) : mass A (blank L) ≤ 20 := by
  have total := sum_le_sum fun x i => h.blanks.deg (v := x) i
  rw [sum_const,smul_eq_mul,t] at total
  obtain ⟨_,even⟩ := mass_even A (blank L)
  change mass A (blank L) ≤ 7 * 3 at total
  omega

private theorem incompatible {n M : ℕ} (cap : n ≤ 13)
    (low : 526 ≤ 64*n) (high : 46*n ≤ 190 + 6*M) (edges : 7*M ≤ n*(n+19)) : False := by
  have line : ∀ j ≤ 13, 9 ≤ j → j*(j+19) + 117 ≤ 41*j := by decide +kernel
  have := line n cap (by omega)
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem exclude_seven (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (m : mass g.graph univ = 252) (s : (∑ x, (L x).card) = 40)
    (t : (blank L).card = 7) (p : (once L).card = 14) : False := by
  have h := of_layer g ok
  have small := small_labels (L := L) (by omega)
  have base : 44 + 2*gains g.graph L + 14*mass g.graph univ ≤
      edgeTotal g.graph L + 2*fees g.graph L := by
    have := gain_fee h
    have := sum_nine_through41 ok g long (by omega)
    omega
  have cap := blank_cap h t
  have c := LocalPrices.covers ok g
  have low : 526 ≤ 64*(selected g.graph L).card := by
    have v := vertex_sum false h m c small
    have e := edge_sum false h small
    simp [factor,correction] at v e
    omega
  have high : 46*(selected g.graph L).card ≤ 190 + 6*mass g.graph (selected g.graph L) := by
    have v := vertex_sum true h m c small
    have e := edge_sum true h small
    simp [factor,correction] at v e
    omega
  have sub : selected g.graph L ⊆ supportOf (fun x => extra (L x).card) := by
    intro x i
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_selected.mp i).1]; decide⟩
  have size := card_le_card sub
  rw [LowPairs.extra_support,t,p] at size
  have bound := h.thin.low_mass (by simp) (subset_univ (selected g.graph L))
    (fun _ i => (mem_selected.mp i).2.le)
  exact incompatible (by omega) low high bound

end Erdos151.MarkSums.SevenPrices
