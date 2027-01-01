"""Isolated endpoint applications, retaining the original tests from apply112."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply112
from focus103 import replace


def marked():
    """The 26/75 exclusion is unnecessary once SixPairFloor is passed through."""
    _, body = apply112.marked().split('  let K : Label', 1)
    body = '  let K : Label' + body.split('  have := rule test.2.1 n', 1)[0]
    body = body.removesuffix('  have bonus : pairBonus M K = 1 := by simp [pairBonus,n,six]\n')
    assert body.endswith('  intro n\n')
    header = apply112.source().split('def Local132_112', 1)[1]
    premise, proof = header.split('set_option synthInstance.maxSize', 1)
    premise = replace(premise, 'PairFloors r.graph M →', 'PairFloors r.graph M → SixPairFloor r.graph M →')
    proof = replace(proof, 'endpoint132_112 (localCuts : Local132_112)',
                    'endpoint132_113 (test : Tests113)')
    proof = replace(proof, 'localCuts Y r M t p s ok all degree pairs',
                    'local113 test Y r M t p s ok all degree pairs floor')
    return '''import MathProofs.Erdos151.RamseyApply112
import MathProofs.Erdos151.RamseyPlaced112

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen LinkedRows110

def Tests113 : Prop := Placed112.Exclude 25 66 ∧ Placed112.Exclude 26 76

def Local132_113''' + premise + '''set_option synthInstance.maxSize 2048 in
theorem local113 (test : Tests113) : Local132_113 := by
  intro Y r M t p s ok h degree pairs floor a g b ne
''' + body + '''  have lo : 152 ≤ mass r.graph T + 2*(∑ x ∈ T, (M x).card) :=
    floor a b ne size n
  have := rule test.2 n
  omega

set_option synthInstance.maxSize''' + proof


def unmarked():
    """Reuse the 131 proof after the strengthened choice of a minimum."""
    proof = apply112.unmarked().split('theorem endpoint131_112', 1)[1]
    proof = replace(proof, 'FourSixes', 'FiveSixes')
    proof = replace(proof, 'impossible112', 'impossible113')
    return '''import MathProofs.Erdos151.RamseyUnmarked112
import MathProofs.Erdos151.RamseyFive113

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Parity104 (deg)
open Quiet111

set_option synthInstance.maxSize 2048 in
theorem endpoint131_113''' + proof


def emit(folder):
    for stem, fn in [('Marked', marked), ('Unmarked', unmarked)]:
        with (folder / f'Ramsey{stem}113.lean').open('x') as out:
            out.write(fn())
