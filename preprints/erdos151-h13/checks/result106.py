"""Assemble the isolated endpoint applications. Keep the large chains separate."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import block

HEADER = """import MathProofs.Erdos151.RamseyReduced105
import MathProofs.Erdos151.RamseyCensus106
import MathProofs.Erdos151.RamseyGain106
import MathProofs.Erdos151.RamseyDouble106

/-! Isolated applications of the two-floor census and the local restoration bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen
open CutFloor104 (Next next_cut)

theorem census106 (floors : Census106.BySize) (base : Tied105) (more : Next 54) :
    Census34 :=
  Census106.censusBySize floors (tied105 base) (next_cut more)

namespace MarkSums
open Endpoint100

def Local131 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ forty →
    layerTest 9 6 30 118 134 X L false = true →
    Loss105.Bound r.graph → DegreeBudget r.graph L 131 → PairFloors r.graph L →
    Gain106.Floors r.graph L

set_option synthInstance.maxSize 2048 in
theorem endpoint131_local (six : SixFloor104) (base : Tied105) (more : Next 55)
    (orders : Local131) (outside : Endpoint117 131 other) (rest : Endpoint117 131 remaining) :
    Endpoint117 131 forty131 := by
  refine endpoint131_total six base more ?_ outside rest
  intro X r out L inv i ok h degree p
  have small (x) : (L x).card ≤ 3 := by
    have cap : Parity104.deg r.graph x + max 1 (L x).card ≤ 9 := degree.1 x
    have := h.minDeg x
    omega
  have facts : (∑ x, (L x).card) = 40 ∧
      (((blank L).card = 2 ∧ (once L).card = 24) ∨
       ((blank L).card = 3 ∧ 22 ≤ (once L).card ∧ (once L).card ≤ 24)) := by
    simp only [forty,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
    omega
  exact Gain106.total (of_layer r ok) (fun a => (inv.1.1.1.1.1 a).1) small facts.1 facts.2
    (orders X r out L inv i ok h degree p)

namespace Price106
open Parity104
variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}"""


def prices():
    # Private helpers from the checked modules, now in a separate namespace.
    # The upper and lower price proofs use the same signature for contacts.
    return '\n\n'.join([
        block('Hot105', 'private theorem outside', 'theorem pair_bound'),
        block('Hot105', 'private theorem contacts', 'theorem double_mass'),
        block('Hot105', 'private theorem intersections', 'set_option maxHeartbeats 800000 in\n/-- Five'),
        block('GoodSixPrices', 'private theorem upper', 'theorem two_contacts')])


END = r"""def Floor25 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b, b ≠ a → Hot105.Good A L a → restoredOrder L {b,a} = 25 →
    136 ≤ mass A (Frozen.inside L (univ \ {b,a})) +
      2 * (∑ x ∈ Frozen.inside L (univ \ {b,a}), (L x).card)

theorem layout (h : Rows A L) (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (long : ∀ i, 6 ≤ (row L i).card) :
    Double106.Layout A L := by
  have small := Hot104.small t p s
  have cover : univ = blank L ∪ twice L ∪ once L := by
    ext z
    have := small z
    simp only [mem_union,mem_once,blank,twice,mem_filter,mem_univ,true_and,true_iff]
    omega
  refine ⟨h,h.private_full p,?_,?_⟩
  · have eq := congrArg card cover
    rw [card_union_of_disjoint (Frozen.parts L).2,card_union_of_disjoint (Frozen.parts L).1,
      t,p,card_univ,Fintype.card_fin] at eq
    omega
  intro i
  obtain ⟨eq,dis⟩ := split_row small i
  have n := long i
  rw [← eq,card_union_of_disjoint dis,h.private_full p i] at n
  omega

/- The price is at least the union size at orders 25 and 26, and the
eleven-link bound suffices on all smaller unions. -/
set_option maxHeartbeats 1200000 in
theorem heavy (h : Rows A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (f : Floor25 A L) (floor : Hot105.Floor26 A L) (g : Hot105.Good A L a) :
    Double106.Heavy A L a := by
  have small := Hot104.small t p s
  have six := g.1
  have inter := intersections h p small six
  have rest := Frozen.sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a),six,s] at rest
  have line (b) (i : b ∈ univ.erase a) :
      (row L b).card + 6 ≤ links A (row L a) (row L b) + (row L b ∩ row L a).card := by
    have ne := (mem_erase.mp i).1
    have cap := short_union h six g.2.1 b
    have add := card_union_add_card_inter (row L b) (row L a)
    have n : restoredOrder L {b,a} + (row L b ∪ row L a).card = 38 := by
      have size := card_le_card (subset_univ (row L b ∪ row L a))
      rw [card_univ,Fintype.card_fin] at size
      rw [restoredOrder,outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega
    by_cases first : restoredOrder L {b,a} = 25
    · have v : 13 ≤ links A (row L a) (row L b) := by
        apply transfer h m s paid b a 3
        have := f a b ne g first
        unfold restoredOrder at first
        dsimp only
        omega
      omega
    by_cases second : restoredOrder L {b,a} = 26
    · have v : 12 ≤ links A (row L a) (row L b) := by
        apply transfer h m s paid b a 2
        have := floor a b ne six second
        unfold restoredOrder at second
        dsimp only
        omega
      omega
    have := Hot105.pair_bound h m s paid six g.2.1 g.2.2 ne
    omega
  have bound := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,inter,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  have price := contact_sum h small t p six
  obtain ⟨eq,dis⟩ := split_row small a
  rw [← eq,card_union_of_disjoint dis,h.private_full p a] at six
  exact ⟨by omega,by omega⟩

end Price106

def Local132 : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph 132 132 Y) (M : Point → Label),
    (blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
    layerTest 9 6 30 118 134 Y M false = true → Price106.Floor25 r.graph M

set_option synthInstance.maxSize 2048 in
theorem endpoint132_local (orders : Local132) : Endpoint117 132 only132 := by
  apply endpoint132_105
  intro Y r out M inv listed shape degree pairs budget seven old price sat upper floor charge contacts many
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    obtain ⟨t,p,s⟩ := (show (blank M).card = 2 ∧ (once M).card = 24 ∧
        (∑ x, (M x).card) = 40 by simpa only [Prod.mk.injEq] using List.mem_singleton.mp listed)
    obtain ⟨a,b,ne,ga,gb,_⟩ := many
    have h := of_layer r ok
    have all := Price106.layout h t p s (fun i => (inv.1.1.1.1.1 i).1)
    have paid := degree.2.2 (by omega)
    have f := orders Y r M t p s ok
    exact (all.incompatible ne (Price106.heavy h m t p s paid f floor ga)
      (Price106.heavy h m t p s paid f floor gb)).elim

end MarkSums
end Erdos151"""


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('\n\n'.join([HEADER, prices(), END]))
