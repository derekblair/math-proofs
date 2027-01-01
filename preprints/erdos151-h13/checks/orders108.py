"""Use the pair and six-row floors already present in Endpoint117."""
from collections import Counter
from itertools import combinations_with_replacement
import sys


def check():
    """Compare §872 with the endpoint prices on all length and overlap cases."""
    counts = Counter()
    for t in (2, 3):
        for i, j in combinations_with_replacement(range(6, 9), 2):
            for z in range(i + 1):
                n = 38 + z - i - j
                if n > 28:
                    continue
                assert n >= 22
                price = {22: 42, 23: 49, 24: 58 if t == 2 else 56,
                         25: 67 if t == 2 or i == 6 else 66,
                         26: {6: 76, 7: 74, 8: 73}[i], 27: 84, 28: 93}[n]
                base = {22: 42, 23: 49, 24: 56, 25: 65, 26: 73, 27: 83, 28: 93}[n]
                line = 9*n - 160
                bonus = (int(i == 6) if n == 26 else
                         1 if n == 27 or (n == 25 and i == 6) else max(0, base - line))
                bound = line + bonus - (n == 26 and i == 8)
                if n == 26 and i == 6:
                    assert bound == 75 and price == 76
                    counts['six'] += 1
                elif n == 25 or (n == 24 and t == 2):
                    assert bound < price
                    counts[n] += 1
                else:
                    assert bound == price
                    counts['pair'] += 1
    assert counts == {'pair': 40, 'six': 6, 24: 4, 25: 10}
    print('length and overlap cases', sum(counts.values()))
    print('PairFloors SixPairFloor order-24 order-25')
    print(*(counts[k] for k in ('pair', 'six', 24, 25)))


if __name__ == '__main__':
    if sys.argv[1:] == ['--check'] and __debug__:
        check()
        raise SystemExit
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB orders108.py [--check]')
    print(r"""import MathProofs.Erdos151.RamseyWeakfinish108

/-! The four profiles with forty incidences. At the endpoint the only
additional prices are at 24 with two blanks, and at 25. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Endpoint100
open CutFloor104 (Next)

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}

/-- The upper bound is part of the existing pair test. The two rows
are independent and each has at most eight vertices. -/
theorem order_range108 (h : Rows A L) (p : PairFloors A L) (ne : a ≠ b) :
    22 ≤ restoredOrder L {a,b} ∧ restoredOrder L {a,b} ≤ 28 := by
  have hi := (p {a,b} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).1
  have eq : restoredOrder L {a,b} + (row L a).card + (row L b).card =
      38 + Gain106.overlap L {a,b} := Gain106.union_size L a b
  have := h.thin.cap _ (subset_univ _) (h.row_ind a)
  have := h.thin.cap _ (subset_univ _) (h.row_ind b)
  omega

def LocalPrices108 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b : Fin 6, a ≠ b →
    (restoredOrder L {a,b} = 24 → (blank L).card = 2 → 116 ≤ Gain106.arcs A L {a,b}) ∧
    (restoredOrder L {a,b} = 25 →
      2 * Gain106.floorAt (blank L).card (min (row L a).card (row L b).card) 25 ≤
        Gain106.arcs A L {a,b})

private theorem ordinary108 (t d n : ℕ) (lo : 22 ≤ n) (hi : n ≤ 28)
    (plain : n = 24 → t ≠ 2) (small : n ≠ 25) (mid : n ≠ 26) :
    2 * Gain106.floorAt t d n + 320 =
      18 * n + 2 * (if n = 27 then 1 else DeepFloors.base n + 160 - 9*n) := by
  rcases (show n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 27 ∨ n = 28 by omega) with e|e|e|e|e
  · subst n; rfl
  · subst n; rfl
  · subst n
    change 2 * (if t = 2 then 58 else 56) + 320 = 432
    rw [if_neg (plain rfl)]
  · subst n; rfl
  subst n; rfl

/-- At 26 a six uses the dedicated premise. A seven excludes the loss
for two tall rows. In all other cases at most one edge can be lost. -/
private theorem middle108 (ne : a ≠ b) (mid : restoredOrder L {a,b} = 26)
    (six : SixPairFloor A L)
    (low : 18 * 26 + 2 * pairBonus L {a,b} ≤
      Gain106.arcs A L {a,b} + 320 + 2 * pairLoss L {a,b}) :
    2 * Gain106.floorAt (blank L).card (min (row L a).card (row L b).card) 26 ≤
      Gain106.arcs A L {a,b} := by
  let d := min (row L a).card (row L b).card
  change 2 * (if d = 6 then 76 else if d = 7 then 74 else 73) ≤ _
  by_cases first : d = 6
  · rw [if_pos first]
    unfold d at first
    rcases (show (row L a).card = 6 ∨ (row L b).card = 6 by omega) with e|e
    · have paid := six a b ne.symm e (by rw [pair_comm b a]; exact mid)
      rw [pair_comm b a] at paid
      exact paid
    exact six b a ne e mid
  rw [if_neg first]
  by_cases second : d = 7
  · rw [if_pos second]
    have miss : ¬ ({a,b} : Label) ⊆ tall L := by
      intro both
      have := (mem_filter.mp (both (mem_insert_self _ _))).2
      have := (mem_filter.mp (both (show b ∈ ({a,b} : Label) by simp))).2
      unfold d at second
      omega
    rw [pairLoss,if_pos mid,if_neg miss] at low
    omega
  rw [if_neg second]
  have bound : pairLoss L {a,b} ≤ 1 := by unfold pairLoss; split_ifs <;> omega
  omega

theorem floors108 (h : Rows A L) (p : PairFloors A L) (six : SixPairFloor A L)
    (prices : LocalPrices108 A L) : Gain106.Floors A L := by
  intro a b ne
  obtain ⟨lo,hi⟩ := order_range108 h p ne
  have low : 18 * restoredOrder L {a,b} + 2 * pairBonus L {a,b} ≤
      Gain106.arcs A L {a,b} + 320 + 2 * pairLoss L {a,b} :=
    (p {a,b} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).2
  refine ⟨hi,?_⟩
  change 2 * Gain106.floorAt (blank L).card (min (row L a).card (row L b).card)
    (restoredOrder L {a,b}) ≤ Gain106.arcs A L {a,b}
  by_cases mid : restoredOrder L {a,b} = 26
  · rw [mid] at low ⊢
    exact middle108 ne mid six low
  by_cases small : restoredOrder L {a,b} = 25
  · rw [small]
    exact (prices a b ne).2 small
  by_cases special : restoredOrder L {a,b} = 24 ∧ (blank L).card = 2
  · rw [special.1,special.2]
    exact (prices a b ne).1 special.1 special.2
  have ordinary := ordinary108 (blank L).card (min (row L a).card (row L b).card)
    _ lo hi (fun e t => special ⟨e,t⟩) small mid
  have no : ¬ (restoredOrder L {a,b} = 25 ∧ hasSixRow L {a,b}) := fun w => small w.1
  simp only [pairBonus,pairLoss,if_neg mid,if_neg no] at low
  exact Nat.le_of_add_le_add_right (ordinary.le.trans low)

def OnForty108 (P : SimpleGraph Point → (Point → Label) → Prop) : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ forty →
    layerTest 9 6 30 118 134 X L false = true →
    Weak106.Limits r.graph → DegreeBudget r.graph L 131 → PairFloors r.graph L →
    P r.graph L

abbrev Prices108 := OnForty108 LocalPrices108

/-- The older interface does not pass on the six-row floor. -/
theorem orders108 (prices : Prices108) (six : OnForty108 SixPairFloor) : Orders106 := by
  intro X r out L inv i ok h degree p
  exact floors108 (of_layer r ok) p (six X r out L inv i ok h degree p)
    (prices X r out L inv i ok h degree p)

set_option synthInstance.maxSize 2048 in
theorem forty108 (base : Tied105) (more : Next 55) (prices : Prices108) :
    Endpoint117 131 forty := by
  intro X r out L inv i shape degree p budget seven old price sat upper six charge contacts
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := limits108 base more r out seven old
    have rows := of_layer r ok
    have floors := floors108 rows p six (prices X r out L inv i ok h degree p)
    have small (x) : (L x).card ≤ 3 := by
      have cap : Parity104.deg r.graph x + max 1 (L x).card ≤ 9 := degree.1 x
      have := h.minDeg x
      omega
    have facts : (∑ x, (L x).card) = 40 ∧
        (((blank L).card = 2 ∧ (once L).card = 24) ∨
         ((blank L).card = 3 ∧ 22 ≤ (once L).card ∧ (once L).card ≤ 24)) := by
      simp only [forty,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
      omega
    have total := Gain106.total rows (fun a => (inv.1.1.1.1.1 a).1) small facts.1 facts.2 floors
    exact (incompatible i (upper106 r h degree i)
      (Accounts106.lower r h rows degree i total)).elim

set_option synthInstance.maxSize 2048 in
theorem endpoint131_prices108 (base : Tied105) (more : Next 55) (prices : Prices108)
    (outside : Endpoint117 131 other) (targets : Targets108)
    (three : Endpoint117 131 three107) (seven : Endpoint117 131 seven107) :
    Endpoint117 131 forty131 := by
  have two : Endpoint117 131 two107 := rows_of_targets108 base more targets
  have nextCut : Endpoint99.At131 := fun s v c => CutFloor104.next_cut more s v c
  apply nineteen106 few107 (copy105 base) nextCut
  intro X r out L inv listed shape degree p budget cut old price sat upper floor charge contacts
  rcases Endpoint100.partition.2.2 _ listed with i|i|i
  · exact forty108 base more prices X r out L inv i shape degree p budget cut old price sat
      upper floor charge contacts
  · exact outside X r out L inv i shape degree p budget cut old price sat upper floor charge contacts
  rcases split107 _ i with j|j|j
  · exact two X r out L inv j shape degree p budget cut old price sat upper floor charge contacts
  · exact three X r out L inv j shape degree p budget cut old price sat upper floor charge contacts
  exact seven X r out L inv j shape degree p budget cut old price sat upper floor charge contacts

end Erdos151.MarkSums""")
