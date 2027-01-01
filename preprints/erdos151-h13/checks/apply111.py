"""Attach the unmarked 26/77 and simplified 132 comparisons to Endpoint117."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint132_110 import RESULT
from focus103 import replace
from endpoint103 import _read


HEADER = """import MathProofs.Erdos151.RamseyCover110
import MathProofs.Erdos151.RamseyWindow111
import MathProofs.Erdos151.RamseySeparation111

/-! Isolated endpoint applications. Both 26/77 exclusions are inputs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen LinkedRows110
open LinkedGraph110 (graph price)

theorem unmarked111 (strike : Strike108) (base : Tied105) (more : Sparse110.Checks)
    (first : Quiet111.Exclude Quiet111.early) (last : Quiet111.Exclude Quiet111.later)
    {Y : Point → Finset Point} (r : ResidualGraph 131 131 Y)
    (seven : Cuts76 r.graph) (old : Cuts67 r.graph) : Contains34 Y := by
  by_contra out
  obtain ⟨low,need⟩ := clean110 strike base more r out seven old
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  exact Quiet111.impossible r.thin34 m low need first last

set_option synthInstance.maxSize 2048 in
theorem endpoint131_111 (strike : Strike108) (base : Tied105) (more : Sparse110.Checks)
    (first : Quiet111.Exclude Quiet111.early) (last : Quiet111.Exclude Quiet111.later) :
    Endpoint117 131 forty131 := by
  intro Y r out M inv listed shape degree p budget seven old
  exact (out (unmarked111 strike base more first last r seven old)).elim"""


def source():
    local = RESULT[RESULT.index('def Local132_110'):]
    local = local.replace('Local132_110','Local132_111')
    local = replace(local, 'endpoint132_110', 'endpoint132_111')
    local = replace(local, 'Cut (Point', 'Separation111.Cut (Point')
    local = replace(local, 'graphData.impossible cuts', 'Separation111.impossible graphData cuts')
    # Cover110 already inlines PocketCover110 in the isolated chain.
    blank = _read('Blank111').split('/-!', 1)[1]
    header = HEADER.replace('/-!', '/-!' + blank + '\n/-!', 1)
    return header + '\n\n' + local


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('usage: python3 -IB apply111.py')
    print(source())
