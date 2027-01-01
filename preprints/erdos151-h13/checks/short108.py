"""The row of length six in the isolated endpoint replay."""
from ast import literal_eval
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import block, replace
from ring108 import SOURCE


def check():
    nine = literal_eval(SOURCE.split('def nine108 : List Counts :=',1)[1].split('set_option',1)[0].strip())
    four = literal_eval(END.split('def last108 : List Counts :=',1)[1].split('theorem',1)[0].strip())
    assert [z for z in nine if z[2] >= 42] == four
    assert len(nine) == 9 and len(four) == 4
    print('blanks private incidences length/spare cases other-row checks minimum margin (doubled)')
    for t,p,s in nine:
        if s >= 42:
            continue
        assert (s,t) in ((40,2),(40,3),(40,4),(41,2),(41,3)) and s+2*t+p == 68
        room = 44-s-t
        d = 0 if s == 40 and t >= 3 else 3 if (s,t) == (41,2) else 2
        count = checks = 0
        margins = set()
        for lengths in product((6,7,8), repeat=6):
            if sum(lengths) != s:
                continue
            for spare in product(range(room+1), repeat=6):
                if sum(spare) > room:
                    continue
                count += 1
                k,a = min((spare[i],i) for i,j in enumerate(lengths) if j == 6)
                assert k == 0 or (k == 1 and t == 2)
                c,w = {0:(18,0),2:(6,2),3:(8,2) if k else (0,3)}[d]
                for b,j in enumerate(lengths):
                    if a == b:
                        continue
                    assert s != 41 or not k or j >= 7
                    for z in range(7):
                        n = 32-j+z
                        if n > 28:
                            continue
                        f = {24:d,25:max(1,d),26:2,27:1,28:1}[n]
                        assert c+w*j <= 2+2*j+2*(f+z)
                        checks += 1
                upper = 10+2*(s-6)+10*s+2*(18+s)+2*room+8*k
                margins.add(510+5*c+w*(s-6)-upper)
        assert count and min(margins) > 0
        print(t,p,s,count,checks,min(margins))
    print('remaining at 131', four)


HEADER = """import MathProofs.Erdos151.RamseyRing108

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Short108
open Frozen Parity104
variable {A : SimpleGraph Point} {L : Point → Label}"""

END = """namespace Erdos151.MarkSums
open Frozen Endpoint100
open CutFloor104 (Next)

def last108 : List Counts := [(0,24,44),(1,23,43),(1,24,42),(2,22,42)]

theorem split108 : ∀ z ∈ nine108, z ∈ last108 ∨ Short108.lengths z.2.2 z.1 := by
  unfold Short108.lengths
  decide +kernel

def ShortPrices108 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Short108.lengths (∑ x, (L x).card) (blank L).card →
    layerTest 9 6 30 118 134 X L false = true →
    (∀ x, 7 ≤ Parity104.deg r.graph x) → DegreeBudget r.graph L 131 →
    PairFloors r.graph L → Short108.Local r.graph L

set_option synthInstance.maxSize 2048 in
theorem endpoint131_short (strike : Strike108) (base : Tied105) (more : Next 55)
    (cost : ShortPrices108) (test : Endpoint117 131 last108) : Endpoint117 131 forty131 := by
  intro X r out L inv listed shape degree p budget cut old price sat upper floor charge contacts
  obtain ⟨low,need⟩ := clean108 strike base more r out cut old
  have i := filter108.2 _ listed (labels108 low degree)
  rcases split108 _ i with j|j
  · exact test X r out L inv j shape degree p budget cut old price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have prices := cost X r out L inv j ok low degree p
    exact (Short108.short_row r ok need low (fun a => (inv.1.1.1.1.1 a).1)
      degree p floor prices j).elim

end Erdos151.MarkSums"""


def source():
    # Avoid pulling the full predecessor chains into the isolated build.
    # The smaller versions of the two elementary union lemmas take the
    # row indices in the opposite order in the mass bound.
    lower = block('SixLower108', 'def spare', 'end Erdos151')
    lower = replace(lower, 'GoodSix.union_mass h a b', 'union_bound h b a')
    lower = replace(lower, 'TripleBlocks.row_complement', 'outside')
    return '\n\n'.join([
        HEADER, block('Hot105','private theorem outside','set_option maxHeartbeats'),
        block('FiveContacts','theorem row_contacts'), lower, 'end Erdos151.MarkSums.Short108',
        block('SixUpper108','namespace Erdos151','end Erdos151'), 'end Erdos151.MarkSums.Short108',
        block('Short108','namespace Erdos151','end Erdos151'), 'end Erdos151.MarkSums.Short108',
        END])


if __name__ == '__main__':
    if sys.argv[1:] == ['--check'] and __debug__:
        check()
    elif len(sys.argv) == 1:
        print(source())
    else:
        raise SystemExit('usage: python3 -IB short108.py [--check]')
