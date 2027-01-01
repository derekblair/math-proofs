"""Assemble the isolated 110 replay, extending the original endpoint predicate."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint103 import _defs, _read
from focus103 import replace

HEAD = """import MathProofs.Erdos151.RamseyApply109
import MathProofs.Erdos151.RamseySparseApply110
import MathProofs.Erdos151.RamseyEndpoint132_110
import MathProofs.Erdos151.RamseyBlank110
import MathProofs.Erdos151.RamseyFortyTwo110"""

EXTRA = """noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

def RowPrices110 : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph 131 131 Y), ¬ Contains34 Y →
    ∀ M : Point → Label, PartnerInventory M (∑ i, (Y i).card) →
    ((blank M).card,(once M).card,∑ x, (M x).card) ∈ last108 →
    (∑ x, (M x).card) = 42 → DegreeBudget r.graph M 131 → PairFloors r.graph M →
    (∀ y, 7 ≤ Parity104.deg r.graph y) → (∀ y, 2 ≤ Parity104.load r.graph y) →
    layerTest 9 6 30 118 134 Y M false = true → FortyTwo110.Floors r.graph M

def Rows110 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  (∑ x, (L x).card) = 42 →
    (∀ a, (row L a).card = 6 → 1 ≤ Short108.spare A L a) ∧
    (univ.filter fun a => (row L a).card = 6).card + (blank L).card ≤ 2"""

TAIL = """set_option synthInstance.maxSize 2048 in
theorem endpoint131_110 (strike : Strike108) (base : Tied105) (more : Sparse110.Checks)
    (cost : ShortPrices108) (prices : RowPrices110) (test : Last110 131 last108) :
    Endpoint117 131 forty131 := by
  apply endpoint131_shared strike base more cost
  intro Y r out M inv listed shape degree p budget cut old price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    obtain ⟨low,need⟩ := clean110 strike base more r out cut old
    have reduced : Rows110 r.graph M := by
      intro s
      have t : 1 ≤ (blank M).card := by
        simp only [last108,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
        omega
      have full : (blank M).card = 1 → (once M).card = 24 := by
        simp only [last108,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
        omega
      have small (x) : (M x).card ≤ 2 := by
        have cap : Parity104.deg r.graph x + max 1 (M x).card ≤ 9 := degree.1 x
        have := low x
        omega
      have localCost := FortyTwo110.prices (of_layer r ok) small full
        (fun a => (inv.1.1.1.1.1 a).1) p (prices Y r out M inv listed s degree p low need ok)
      exact ⟨fun _ six => FortyTwo110.forced r ok low need degree s t localCost six,
        FortyTwo110.count r ok low need degree s t localCost⟩
    exact ok.symm.trans (test Y r out M inv listed shape degree p budget cut old price sat upper
      floor charge contacts low need reduced)

end Erdos151.MarkSums"""


def source():
    header = replace(_read('Contact110'), 'import MathProofs.Erdos151.RamseyContact109', HEAD)
    test = replace(_defs('Floor117Limits','Endpoint117'), 'def Endpoint117', 'def Last110')
    end = '    layerTest 9 6 30 118 134 Y M false = false'
    test = replace(test, end, '''    (∀ y, 7 ≤ Parity104.deg r.graph y) → (∀ y, 2 ≤ Parity104.load r.graph y) →
    Rows110 r.graph M →
''' + end)
    return '\n\n'.join((header.rstrip(),EXTRA,test,TAIL))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB apply110.py')
    print(source())
