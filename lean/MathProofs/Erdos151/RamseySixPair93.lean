import MathProofs.Erdos151.RamseyBlank117
import MathProofs.Erdos151.RamseyGoodSixEdges
import MathProofs.Erdos151.RamseySharedCut

/-! The extra edge at order 26 applies even to a six missed
by an eight. Sum the actual gains instead of replacing all five
by a uniform lower bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label} {A : SimpleGraph Point}

def SixPairFloor (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b, b ≠ a → (row L a).card = 6 → restoredOrder L {b,a} = 26 →
    152 ≤ mass A (Frozen.inside L (univ \ {b,a})) +
      2 * (∑ x ∈ Frozen.inside L (univ \ {b,a}), (L x).card)

local notation "mark" => (fun a : Fin 6 => @Sum.inr Point (Option (Fin 6)) (some a))

set_option synthInstance.maxSize 2048 in
theorem six_pair_floor (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) : SixPairFloor r.graph L := by
  intro a b ne small size
  have four : (univ \ ({b,a} : Label)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have n : (lifted L (univ \ {b,a})).card = 26 := by
    rw [card_lifted,four]
    exact size
  have m : mark b ∈ dual (rebuild r L) univ (mark a) :=
    mem_dual.mpr ⟨mem_univ _,fun e => ne (mark_injective e),fun e => e⟩
  have first := dual_size (G := rebuild r L) (mem_univ (mark a))
  rw [show (univ : Finset World).card = 41 by simp,mark_degree r L a,small] at first
  rw [← rebuild_mass_inside r L (univ \ {b,a})]
  rw [← two_deletions r L b a] at n ⊢
  have := dual_size (G := rebuild r L) m
  exact ((rebuild_thin ok r).away (mem_univ (mark a))).six76 m n (by omega)

def sixGain (L : Point → Label) (a b : Fin 6) : ℕ :=
  if restoredOrder L {b,a} = 26 then 2 else pairBonus L {b,a}

set_option maxHeartbeats 600000 in
theorem six_gain {a b : Fin 6} (h : Rows A L) (p : PairFloors A L)
    (floor : SixPairFloor A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (s : (∑ x, (L x).card) = 40)
    (six : (row L a).card = 6) (ne : b ≠ a) :
    10 + sixGain L a b ≤ links A (row L a) (row L b) := by
  have cost := exact_row_cost h (by omega) b a
  dsimp only at cost
  have cap := GoodSix.union_mass h a b
  have size := card_le_card (subset_univ (row L b ∪ row L a))
  rw [card_univ,Fintype.card_fin] at size
  unfold sixGain
  split
  next eq =>
    have low := floor a b ne six eq
    rw [row_complement] at low
    rw [restoredOrder,row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin] at eq
    omega
  next out =>
    have low := (p {b,a} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).2
    have zero : pairLoss L {b,a} = 0 := by rw [pairLoss,if_neg out]
    rw [zero,restoredOrder,row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin] at low
    omega

def SixContacts (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a, (row L a).card = 6 → (∑ b ∈ univ.erase a, sixGain L a b) ≤
    3 + links A (through L a) (twice L)

theorem six_contacts (h : Rows A L) (p : PairFloors A L)
    (floor : SixPairFloor A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (n : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) : SixContacts A L := by
  intro a six
  have small (z) : (L z).card ≤ 2 := by have := label_limit L z; omega
  have hi := GoodSix.contact_sum h small t n six
  have low := sum_le_sum (s := univ.erase a) fun b i =>
    six_gain h p floor m t s six (mem_erase.mp i).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at low
  omega

end Erdos151.MarkSums
