"""Replace the degree-six floor by the low-vertex test of loss106.py.
Use the two comparisons of §911 with enlarged witnesses.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import block, replace
from four104 import END131
from four105 import UPPER
from ledger105 import LEDGER, application
from result106 import HEADER as LOCAL

HEADER = """import MathProofs.Erdos151.RamseyResult106
import MathProofs.Erdos151.RamseyCharge106

/-! Two starting floors and a small graph premise at 131. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen
open CutFloor104 (Next next_cut)
namespace Weak106
open Parity104 Parity103 Loss105 Charge106

variable {A : SimpleGraph V}"""


def minimum():
    # Omit the fee at six. Equality still forces an odd matching.
    t = block('Parity104','set_option maxHeartbeats 2000000 in','theorem degrees')
    t = replace(t, '6 ≤ deg A x →', '7 ≤ deg A x →')
    t = replace(t, ' + (if deg A x = 6 then 1 else 0)', '')
    return replace(t, '''(low A).card + (sixes A).card := by
    unfold fee deg low sixes
    rw [sum_add_distrib,← card_filter,← card_filter]''',
                   '''(low A).card := by
    unfold fee deg low
    rw [← card_filter]''')


LIMITS = """def Few : Prop :=
  ∀ (A : SimpleGraph V), Thin A univ 8 → mass A univ = 262 →
    (∀ x, 6 ≤ deg A x) → (∀ x, deg A x = 7 → 1 ≤ load A x) →
    (∀ x, deg A x = 8 → 2 ≤ load A x) → (sixes A).card ≤ 2

structure Limits (A : SimpleGraph V) : Prop where
  thin : Thin A univ 8
  mass_eq : mass A univ = 262
  minDeg : ∀ x, 6 ≤ deg A x
  few : (sixes A).card ≤ 2
  hit : ∀ x, deg A x = 7 → 1 ≤ load A x
  two : ∀ x, deg A x = 8 → 2 ≤ load A x

theorem limits (test : Few) (h : Thin A univ 8) (m : mass A univ = 262)
    (seven : CutFloor103.At A 7 152) (eight : CutFloor103.At A 8 138) :
    (low A).card = 0 ∧ Limits A := by
  have need (x : V) : (7 ≤ deg A x → 1 ≤ load A x) ∧ (deg A x = 8 → 2 ≤ load A x) := by
    have top : deg A x ≤ 8 := h.deg (mem_univ x)
    have := Parity104.split h x
    have g : deg A x = 7 → 152 ≤ mass A (dual A univ x) := seven x
    have k : deg A x = 8 → 138 ≤ mass A (dual A univ x) := eight x
    omega
  have none := Weak106.no_low h m need
  have lower (x : V) : 6 ≤ deg A x := by
    by_contra! small
    have i : x ∈ low A := mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ small⟩
    exact (notMem_empty x) (card_eq_zero.mp none ▸ i)
  have hit (x) (e : deg A x = 7) := (need x).1 e.ge
  have two (x) := (need x).2
  exact ⟨none,h,m,lower,test A h m lower hit two,hit,two⟩

def adjusted (A : SimpleGraph V) :=
  let b := (sixes A).card
  max b (links A (sixes A) (below A) + min (b-1) (links A (sixes A) (rich A)))

def allowance (A : SimpleGraph V) := (22 - 4*(sixes A).card - adjusted A) / 2"""


def budget():
    helper = block('Loss105', 'theorem Bound.neighbor', 'theorem Bound.charge')
    helper = replace(helper, '(x : V) : 1 ≤', '(x : V) (seven : deg A x = 7) : 1 ≤')
    helper = replace(helper, 'h.hit x', 'h.hit x seven')
    inside = block('Loss105', 'theorem Bound.inside', 'set_option maxHeartbeats 1200000 in')
    t = block('Loss105', 'set_option maxHeartbeats 1200000 in', '  have outside := sum_le_sum')
    t = replace(t, '''    let k := links A (sixes A) T
    mass A T + k + 4*b ≤ 22 ∧ b ≤ k ∧ k+10 ≤ mass A T + 2*b := by''',
                '''    let k := adjusted A
    let e := allowance A
    8 ≤ T.card ∧ mass A T ≤ 2*e ∧ 2*e + k + 4*b ≤ 22 ∧ b ≤ k ∧ k+10 ≤ 2*e + 2*b := by''')
    t += r"""
  have outside := Charge106.payment h.thin h.two
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at outside
  have balance := sum_sdiff (f := load A) (subset_univ (below A))
  rw [h.inside] at balance
  change (∑ x, load A x) + _ + _ = _ at u
  have sub : sixes A ⊆ below A := fun _ i => mem_below.mpr (by rw [mem_six.mp i]; decide)
  have line (x) (i : x ∈ below A \ sixes A) : 1 ≤ (neighborsIn A (below A) x).card := by
    obtain ⟨a,b⟩ := mem_sdiff.mp i
    have := mem_below.mp a
    have := mt mem_six.mpr b
    have := h.minDeg x
    exact h.neighbor x (by omega)
  have rest := sum_le_sum line
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at rest
  change (below A).card - (sixes A).card ≤ links A (below A \ sixes A) (below A) at rest
  have add := links_add (G := A) (U := below A)
    (show Disjoint (below A \ sixes A) (sixes A) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self] at add
  have := h.few
  have size : 8 ≤ (below A).card := by omega
  have paid := Charge106.charge h.thin size (sixes A) (Subset.refl _)
  obtain ⟨e,even⟩ := mass_even A (below A)
  dsimp only [allowance,adjusted]
  omega"""
    return '\n\n'.join([helper,inside,t]).replace('Bound','Limits')


def positive():
    t = block('Upper105','theorem reserved_card','end Erdos151.Upper105')
    t = t.replace('Bound A','Limits A')
    t = replace(t, 'let k := links A (sixes A) (below A)', 'let k := adjusted A')
    t = replace(t, '  have r := h.charge (reserved A L)', '''  have rs : reserved A L ⊆ sixes A := inter_subset_right
  have r := Charge106.charge h.thin h.budget.1 (reserved A L) rs
  have extra := links_mono (G := A) (U := rich A) rs''')
    t = replace(t, 'dsimp only at budget ⊢', 'dsimp only [adjusted] at budget ⊢')
    return '''open Hot104 Spare105
open Upper105 (triples reserved)
variable {L : V → Label}

''' + t + '\n\nend Weak106\nnamespace MarkSums'


def ledger():
    # The lower comparison only needs the minimum degree and the load on eights.
    t = LEDGER[LEDGER.index('private theorem prices'):].replace('Bound ', 'Weak106.Limits ')
    return '''open Endpoint100
namespace Accounts106
open Parity104 Spare105 Ledger105
variable {A : SimpleGraph Point} {L : Point → Label}

''' + t.replace('Upper105.labels', 'Weak106.labels').replace('end Ledger105','end Accounts106')


def upper():
    t = UPPER[:UPPER.index('set_option synthInstance')]
    t = replace(t,'upper105','upper106').replace('Loss105.Bound','Weak106.Limits')
    t = replace(t, '  obtain ⟨e,even⟩ := mass_even r.graph (Loss105.below r.graph)', '')
    t = replace(t, '  rw [even] at budget no one two', '  obtain ⟨_,size,capK,bk,kh⟩ := budget')
    t = replace(t, '''  exact ⟨_,_,e,_,Upper105.labels h cap facts.1,cb,h.few,budget.1,budget.2.1,budget.2.2,
    no,one,two,blankEdges,d2,d3⟩''', '''  refine ⟨_,_,Weak106.allowance r.graph,_,Weak106.labels h cap facts.1,cb,h.few,capK,bk,kh,
    ?_,?_,?_,blankEdges,d2,d3⟩
  · exact fun c => (no c).trans size
  · exact fun c => (one c).trans (Nat.add_le_add_right size _)
  exact fun c => (two c).trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _)''')
    return t.rstrip().replace('Upper105.estimates','Weak106.estimates').removesuffix('\nopen Endpoint100')


def apply():
    t = END131[END131.index('set_option synthInstance'):END131.index('theorem endpoint131')]
    t = replace(t, 'obtain ⟨none,few⟩ := Parity104.degrees r.thin34 m (six r out) seven eight',
                'obtain ⟨none,h⟩ := Weak106.limits testLow r.thin34 m seven eight')
    t = replace(t, 'labels none few', 'labels none h.few')
    t += application().replace('Ledger105.', 'Accounts106.').replace('upper105','upper106')
    t = replace(t, 'Loss105.bound r.thin34 m (six r out) seven eight',
                '(Weak106.limits testLow r.thin34 m seven eight).2')
    t = replace(t, 'nineteen104 six firstCut', 'nineteen104 testLow firstCut')
    t += '\n\n' + LOCAL[LOCAL.index('def Local131'):LOCAL.index('namespace Price106')]
    t = replace(t, 'Loss105.Bound', 'Weak106.Limits')
    t = replace(t, 'endpoint131_total six', 'endpoint131_total testLow')
    return (t.replace('six : SixFloor104','testLow : Weak106.Few')
            .replace('nineteen104','nineteen106').replace('endpoint131_total','endpoint131_charged')
            .replace('Local131','Orders106').replace('endpoint131_local','endpoint131_two')
            .rstrip() + '\n\nend MarkSums\nend Erdos151')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('\n\n'.join([HEADER,minimum(),LIMITS,budget(),positive(),ledger(),upper(),apply()]))
