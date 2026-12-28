import MathProofs.Erdos151.RamseyBudget127Strong
import MathProofs.Erdos151.RamseyRowBonus

/-! Apply both new cut bounds in the 34-set. At 127 edges
there are at most three sixes and every triple is on a six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem no_refund (h : Thin A univ 8) (x : Point) : ¬ refund A x := by
  rintro ⟨d,c⟩
  have sz := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at sz
  have := h.cut25_at_seven (mem_univ x) (by omega) (by omega)
  omega

theorem no_tight_cut (h : Thin A univ 8) (x : Point) : ¬ tight A x := by
  rintro ⟨d,c⟩
  have sz := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at sz
  have := (h.away (mem_univ x)).floor84 (by omega)
  omega

theorem three_sixes127 (h : Thin A univ 8) (m : mass A univ = 254) :
    (sixes A).card ≤ 3 := by
  have cost := allowance127 h m (no_refund h)
  have left := card_le_card (show sixes A ⊆ low A from
    fun _ i => mem_low.mpr (mem_sixes.mp i).le)
  have right := card_le_card (show sixes A ⊆ loose127 A from
    fun x i => mem_filter.mpr ⟨mem_univ _,(mem_sixes.mp i).le,no_tight_cut h x⟩)
  omega

theorem triple_limit127 (h : Rows A L) (m : mass A univ = 254) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 68 + (triples L).card ∧
      (triples L).card ≤ 3 := by
  have floor := no_fives127 h.thin m (no_refund h.thin)
  have small (x) : (L x).card ≤ 3 := by
    have := floor x
    have := h.degree x
    omega
  have sub : triples L ⊆ sixes A := by
    intro y i
    have := h.degree y
    have := mem_triple.mp i
    exact mem_sixes.mpr (le_antisymm (by omega) (floor y))
  exact ⟨count_triples small,(card_le_card sub).trans (three_sixes127 h.thin m)⟩

set_option maxHeartbeats 1000000 in
theorem joint_price127 (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 254)
    {n : ℕ} (s : (∑ x, (L x).card) = 36+n) (hi : n ≤ 5) :
    12*(blank L).card + 2*blankLoad A L + 13*(triples L).card + 273 ≤
      76*n + 4*n.choose 2 := by
  have bonus := net_bonus h p long s hi
  have lines := p.total
  have loaded := loaded_ledger h
  have fee := gain_fee h
  have contacts := six_contacts127 c
  have few := three_sixes127 h.thin m
  have price := mixed127 h m (no_refund h.thin) (no_tight_cut h.thin)
  rw [extra_weight] at price
  omega

theorem joint_forty127 (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 254)
    (s : (∑ x, (L x).card) = 40) :
    12*(blank L).card + 13*(triples L).card ≤ 55 := by
  have t := joint_price127 h p c long m (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at t
  omega

theorem forty_one127 (h : Rows A L) (p : PairFloors A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 254)
    (s : (∑ x, (L x).card) = 41) :
    24*(blank L).card + 13*(triples L).card ≤ 213 := by
  have t := joint_price127 h p c long m (n := 5) s (by decide)
  rw [show Nat.choose 5 2 = 10 by decide] at t
  have spare := blank_spare127 h m (no_refund h.thin)
  rw [extra_weight] at spare
  omega

end Erdos151.MarkSums.WalkDeficit
