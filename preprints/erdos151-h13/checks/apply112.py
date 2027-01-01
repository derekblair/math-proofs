"""Isolated 131- and 132-edge reductions for the original Endpoint117 tests.

Keep the inventory definitions and the proofs used in these applications.
Use the two local floors at 132 or derive them from the three placement tests.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import endpoint103
import endpoint132_110
import four104
import four105
import result106
import ring108
from endpoint103 import _defs
from focus103 import block, replace


def definitions():
    base = endpoint103.source().split('namespace DeepFloors', 1)[1].split('namespace Endpoint99', 1)[0]
    return '\n\n'.join([
        '''import MathProofs.Erdos151.RamseyHot105
import MathProofs.Erdos151.RamseyInside

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen''',
        _defs('Long', 'LongRows'),
        _defs('Inventory', 'LongInventory'),
        _defs('ContactTests', 'ContactInventory'),
        _defs('Boundary', 'BoundaryInventory'),
        _defs('PartnerTests', 'PartnerInventory'),
        'namespace ActiveCuts', _defs('ActiveFloors', 'seven'), 'end ActiveCuts',
        'namespace MarkSums', _defs('MarkWeights', 'Point', 'Label'),
        _defs('Floor129Limits', 'Cuts67'), 'end MarkSums',
        'namespace DeepFloors' + base.rstrip(),
        _defs('Endpoint128', 'only132'), four104.branches(), four105.LAST,
    ])


def prices():
    layout = result106.END.split('theorem layout', 1)[1].split('/- The price', 1)[0]
    return '\n\n'.join([
        '''import MathProofs.Erdos151.RamseyTests112
import MathProofs.Erdos151.RamseyLinkedGraph110

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen
namespace Price106
open Parity104
variable {A : SimpleGraph Point} {L : Point → Label} {a : Fin 6}''',
        block('Hot105', 'private theorem contacts', 'theorem double_mass'),
        block('GoodSixPrices', 'private theorem upper', 'theorem two_contacts'),
        'theorem layout' + layout.rstrip(), 'end Price106',
        'open LinkedRows110\nopen LinkedGraph110 (graph price)',
        endpoint132_110.source().split('namespace Bridge132_110', 1)[1].split(
            'def Local132_110', 1)[0].strip().replace('open Parity104 (V deg)',
                                                     'namespace Bridge132_110\nopen Parity104 (V deg)'),
        'end Erdos151.MarkSums\n',
    ])


def source():
    local = endpoint132_110.RESULT.split('def Local132_110', 1)[1]
    start, proof = local.split(' ∧\n      ∀ a b, Good (graph M)', 1)
    proof = proof[proof.index('set_option synthInstance.maxSize'):]
    proof = replace(proof, 'endpoint132_110', 'endpoint132_112')
    proof = replace(proof, 'Local132_110', 'Local132_112')
    proof = replace(proof, 'obtain ⟨floors,cuts⟩ :=', 'have floors :=')
    proof = replace(proof, '(graphData.impossible cuts).elim',
                    '(Restore112.impossible (residual_of_layer ok) ok all\n'
                    '      (Hot104.small t p s) t graphData).elim')
    return '''import MathProofs.Erdos151.RamseyPrices112
import MathProofs.Erdos151.RamseyRestore112

/-! Only the two marked floors remain as additional hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

def Local132_112''' + start + '\n\n' + proof + '\n'


def unmarked():
    strike = ring108.SOURCE.split('def Strike108', 1)[1].split('theorem clean108', 1)[0]
    return '''import MathProofs.Erdos151.RamseyTests112
import MathProofs.Erdos151.RamseyWindow112

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
section
variable {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)}
''' + block('Regular119', 'theorem ResidualGraph.thin34') + '''
end
end Erdos151

namespace Erdos151.MarkSums
open Parity104 (deg)
open Quiet111

def Strike108''' + strike + '''def Copies112 : Prop :=
  ∀ {Y : Point → Finset Point} (r : ResidualGraph 131 131 Y) (x : Point),
    deg r.graph x = 8 → (mass r.graph (dual r.graph univ x) = 134 ∨
      mass r.graph (dual r.graph univ x) = 136) → Contains34 Y

set_option synthInstance.maxSize 2048 in
theorem endpoint131_112 (copies : Copies112) (strike : Strike108)
    (floors : SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51)
    (first : Exclude strictEarly) (last : Exclude strictLate)
    (at33 : Exclude [(7,33)]) (at41 : FourSixes) : Endpoint117 131 forty131 := by
  intro Y r out M inv listed shape degree p budget cut old
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have eight : CutFloor103.At r.graph 8 138 := by
    intro x d
    have := old x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (copies r x d (by omega))
  have seven : CutFloor103.At r.graph 7 154 := by
    intro x d
    have := cut x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    obtain ⟨u,du,bad⟩ := strike Y r x d (by omega)
    have := eight u du
    omega
  have low := Radius108.seven r.thin34 m seven eight
  have need (x) : 2 ≤ Parity104.load r.graph x := by
    have := low x
    have cap : deg r.graph x ≤ 8 := r.thin34.deg (mem_univ x)
    have split := Parity104.split r.thin34 x
    have a : deg r.graph x = 7 → 154 ≤ mass r.graph (dual r.graph univ x) := seven x
    have b : deg r.graph x = 8 → 138 ≤ mass r.graph (dual r.graph univ x) := eight x
    omega
  exact (impossible112 r.thin34 m low need floors first last at33 at41).elim

end Erdos151.MarkSums
'''


def marked():
    return r'''import MathProofs.Erdos151.RamseyApply112
import MathProofs.Erdos151.RamseyPlaced112

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen LinkedRows110

set_option synthInstance.maxSize 2048 in
theorem local_of_placements (test : Placed112.Tests) : Local132_112 := by
  intro Y r M t p s ok h degree pairs a g b ne
  let K : Label := {b,a}
  let T := Frozen.inside M (univ \ K)
  have small := Hot104.small t p s
  have size : (row M a).card = 6 := by rw [LinkedGraph110.length h small,g.1]
  have six : hasSixRow M K := ⟨b,a,ne,rfl,size⟩
  have notTall : ¬ K ⊆ tall M := by
    intro sub
    have low := (mem_filter.mp (sub (show a ∈ K by simp [K]))).2
    omega
  have low := (pairs K (mem_powersetCard.mpr
    ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).2
  have loss : pairLoss M K = 0 := by simp [pairLoss,notTall]
  rw [loss,mul_zero,add_zero] at low
  obtain ⟨e,eq⟩ := mass_even r.graph T
  have even : mass r.graph T + 2*(∑ x ∈ T, (M x).card) =
      2*(e + ∑ x ∈ T, (M x).card) := by rw [eq,mul_add]
  let r' := residual_of_layer ok
  have layout : Double106.Layout r'.graph M := h
  have rule {n k : ℕ} (input : Placed112.Exclude n k) (o : restoredOrder M K = n) :
      mass r.graph T + 2*(∑ x ∈ T, (M x).card) ≠ 2*k :=
    Placed112.use_test r' ok layout t small g ne input o
  change (restoredOrder M K = 25 → 134 ≤ mass r.graph T + 2*(∑ x ∈ T, (M x).card)) ∧
    (restoredOrder M K = 26 → 154 ≤ mass r.graph T + 2*(∑ x ∈ T, (M x).card))
  change 18 * restoredOrder M K + 2 * pairBonus M K ≤
    mass r.graph T + 2*(∑ x ∈ T, (M x).card) + 320 at low
  constructor
  · intro n
    have bonus : pairBonus M K = 1 := by simp [pairBonus,n,six]
    have := rule test.1 n
    omega
  intro n
  have bonus : pairBonus M K = 1 := by simp [pairBonus,n,six]
  have := rule test.2.1 n
  have := rule test.2.2 n
  omega

theorem endpoint132_placements (test : Placed112.Tests) : Endpoint117 132 only132 :=
  endpoint132_112 (local_of_placements test)

end Erdos151.MarkSums
'''


def emit(folder):
    for stem, fn in [('Tests', definitions), ('Prices', prices), ('Apply', source),
                     ('Unmarked', unmarked), ('Marked', marked)]:
        with (folder / f'Ramsey{stem}112.lean').open('x') as out:
            out.write(fn())


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB apply112.py /absolute/private/gen')
    target = Path(sys.argv[1])
    if not target.is_absolute() or target.resolve().is_relative_to(endpoint103.LEAN.parents[2]):
        raise SystemExit('use private scratch outside the checkout')
    emit(target)
