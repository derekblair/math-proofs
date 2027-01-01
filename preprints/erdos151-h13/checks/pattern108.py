"""Generate the isolated 132 endpoint proof using only placement statistics."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import replace
from result106 import prices, END

HEADER = r"""import MathProofs.Erdos151.RamseyOrders108
import MathProofs.Erdos151.RamseyBlanks

/-! A deficient pair spends all four possible blank contacts on the
remaining doubles. A second good six must pay extra for a partner. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Parity104
namespace Pattern108

variable {A : SimpleGraph Point} {L : Point → Label} {a b j : Fin 6}

def Paid (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) : Prop :=
  ∀ j, j ≠ a → restoredOrder L {j,a} = 25 →
    136 ≤ mass A (Frozen.inside L (univ \ {j,a})) +
      2 * (∑ x ∈ Frozen.inside L (univ \ {j,a}), (L x).card)

def Outer (A : SimpleGraph Point) (L : Point → Label) (a : Fin 6) : Prop :=
  ∃ x ∈ through L a, 1 ≤ (neighborsIn A (blank L) x).card ∧
    ∀ r, L x = {a,r} → 7 ≤ links A (group L a) (group L r)

def Placements (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a j, j ≠ a → Hot105.Good A L a → restoredOrder L {j,a} = 25 →
    (let S := Frozen.inside L (univ \ {j,a})
     mass A S + 2 * (∑ x ∈ S, (L x).card) < 136) →
    4 ≤ links A (twice L ∩ Frozen.inside L (univ \ {j,a})) (blank L) ∧
      ∀ b, b ≠ a → b ≠ j → Outer A L b

theorem private_hits (h : Rows A L) (t : (blank L).card = 2)
    (full : ∀ i, (group L i).card = 4) (i : Fin 6) :
    2 ≤ links A (blank L) (group L i) := by
  have s := sum_le_sum (s := blank L) fun _ u => h.contact u (full i)
  rw [sum_const,smul_eq_mul,mul_one,t] at s
  exact s

theorem quiet (h : Rows A L) (t : (blank L).card = 2)
    (full : ∀ i, (group L i).card = 4)
    (all : 4 ≤ links A (twice L ∩ Frozen.inside L (univ \ {j,a})) (blank L)) :
    links A (through L a) (blank L) = 0 := by
  have cap := h.blank_space
  rw [t,links_flip A (blank L) (twice L)] at cap
  have total := sum_le_sum (s := univ) fun i _ => private_hits h t full i
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have d : Disjoint (through L a) (twice L ∩ Frozen.inside L (univ \ {j,a})) := by
    apply disjoint_left.mpr
    intro x i k
    have u := mem_inside.mp (mem_inter.mp k).2 (mem_filter.mp i).2
    exact (mem_sdiff.mp u).2 (by simp)
  have sub := links_mono (G := A) (U := blank L)
    (union_subset (show through L a ⊆ twice L from filter_subset _ _)
      (inter_subset_left (s₁ := twice L) (s₂ := Frozen.inside L (univ \ {j,a}))))
  rw [links_add d] at sub
  omega"""


def helpers():
    # Reuse the original price calculations within this private scope.
    # One specified partner contributes two additional units.
    s = prices().split('theorem contact_sum')[0].strip()
    s = replace(s, 'private theorem lower (h', 'private theorem lower (outer : Outer A L a) (h')
    s = replace(s, '25 ≤ 2*links', '27 ≤ 2*links')
    s = replace(s, '  have left := sum_le_sum partner', '''  obtain ⟨z,mem,hit,edges⟩ := outer
  have extra := edges (f z) (data z mem).2
  have u := private_hits h t full a
  let price := fun x => links A (blank L) (group L a) + e (f x) +
    (neighborsIn A (blank L) x).card
  have bonus : 10 ≤ price z := by unfold price e; omega
  have rest := sum_le_sum (s := (through L a).erase z) fun x i =>
    partner x (mem_erase.mp i).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem mem,two] at rest
  have boosted : 18 ≤ ∑ x ∈ through L a, price x := by
    rw [← add_sum_erase _ _ mem]
    change (2-1)*8 ≤ ∑ x ∈ (through L a).erase z, price x at rest
    omega
  unfold price at boosted
  have left := boosted''')
    s = replace(s, 'sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,two',
                'sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,two')
    s = replace(s, 'change 2*8 ≤', 'change 18 ≤')
    return s


def total():
    s = END[END.index('set_option maxHeartbeats'):END.index('  have price := contact_sum')]
    s = replace(s, 'theorem heavy', 'theorem total')
    s = replace(s, 'f : Floor25 A L', 'f : Paid A L a')
    s = replace(s, 'f a b ne g first', 'f b ne first')
    s = replace(s, 'Double106.Heavy A L a := by',
                '62 ≤ ∑ b ∈ univ.erase a, links A (row L a) (row L b) := by')
    return s + '  omega'


RESULT = r"""theorem consequence (h : Double106.Layout A L) (t : (blank L).card = 2)
    (shape : Placements A L) (ga : Hot105.Good A L a) (bad : ¬ Paid A L a) :
    links A (through L a) (blank L) = 0 ∧
      ∀ b, b ≠ a → Hot105.Good A L b → Outer A L b := by
  unfold Paid at bad
  push Not at bad
  obtain ⟨k,ne,size,short⟩ := bad
  obtain ⟨all,other⟩ := shape a k ne ga size short
  refine ⟨quiet h.rows t h.full all,?_⟩
  intro b diff gb
  apply other b diff
  intro same
  subst k
  have cap := card_union_le (row L b) (row L a)
  rw [gb.1,ga.1] at cap
  rw [restoredOrder,outside,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at size
  omega

set_option maxHeartbeats 1200000 in
theorem comparison (h : Double106.Layout A L) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (paid : ∀ x, deg A x + max 1 (L x).card = 9)
    (shape : Placements A L) (floor : Hot105.Floor26 A L) (ga : Hot105.Good A L a) :
    (Paid A L a → Double106.Heavy A L a) ∧ ¬ Outer A L a := by
  have small := Hot104.small t p s
  obtain ⟨eq,dis⟩ := split_row small a
  have two : (through L a).card = 2 := by
    have six := ga.1
    rw [← eq,card_union_of_disjoint dis,h.full a] at six
    omega
  have hi := upper h.rows small (h.full a) two
  have count := total h.rows m t p s paid (a := a)
  constructor
  · intro f
    have lo := Price106.contact_sum h.rows small t p ga.1
    have := count f floor ga
    exact ⟨two,by omega⟩
  intro outer
  have f : Paid A L a := by
    by_contra bad
    have zero := (consequence h t shape ga bad).1
    obtain ⟨x,i,hit,_⟩ := outer
    have single := single_le_sum (f := fun y => (neighborsIn A (blank L) y).card)
      (fun _ _ => Nat.zero_le _) i
    unfold links at zero
    omega
  have lo := lower outer h.rows t h.full two
  have limit := sum_le_sum (s := through L a) fun _ i => h.five (mem_filter.mp i).1
  rw [sum_const,smul_eq_mul,two] at limit
  change links A (through L a) (twice L) ≤ 2*5 at limit
  have := count f floor ga
  omega

end Pattern108

def LocalPattern108 : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph 132 132 Y) (M : Point → Label),
    (blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
    layerTest 9 6 30 118 134 Y M false = true → Pattern108.Placements r.graph M
"""


def endpoint():
    s = END[END.index('set_option synthInstance.maxSize'):END.index('    have f := orders')]
    s = replace(s, 'endpoint132_local (orders : Local132)', 'endpoint132_pattern (orders : LocalPattern108)')
    return s + '''    have pattern := orders Y r M t p s ok
    obtain ⟨fa,oa⟩ := Pattern108.comparison all m t p s paid pattern floor ga
    obtain ⟨fb,ob⟩ := Pattern108.comparison all m t p s paid pattern floor gb
    have ca : Pattern108.Paid r.graph M a := by
      by_contra bad
      exact ob ((Pattern108.consequence all t pattern ga bad).2 b ne.symm gb)
    have cb : Pattern108.Paid r.graph M b := by
      by_contra bad
      exact oa ((Pattern108.consequence all t pattern gb bad).2 a ne ga)
    exact (all.incompatible ne (fa ca) (fb cb)).elim

end Erdos151.MarkSums'''


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('\n\n'.join([HEADER, helpers(), total(), RESULT, endpoint()]))
