"""Generate Lean arithmetic proofs for the 16 contact systems in §§736–741.

The graph-to-row implication is outside this check. Columns 0..7 are h,
8..13 are u, 14..28 are e in lexicographic order and 29+6*i+a is x(i,a).
Each exported contradiction takes the selected original inequalities as
hypotheses. Triangle bounds, when used, are conditional on all seven cuts.
"""
import argparse
from hashlib import sha256
from itertools import combinations, groupby
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from contacts132 import problems, verify
from endpoint103 import _defs

HERE = Path(__file__).resolve().parent
NAMES = ([f'h{i}' for i in range(8)] + [f'u{i}' for i in range(6)] +
         [f'e{a}{b}' for a, b in combinations(range(6), 2)] +
         [f'x{i}{a}' for i in range(8) for a in range(6)])
assert len(set(NAMES)) == len(NAMES) == 77


def row(item):
    coeff, bound = item
    sign, = set(coeff.values())
    assert sign in (-1, 1)
    mask = sum(1 << NAMES.index(x) for x in coeff)
    return f'row {hex(mask)} ({sign}) ({bound})'


def system(key, steps, certs):
    nine = key.startswith('9-')
    assert len(steps) == (8 if nine else 1)
    base = steps[0][1][:-1] if nine else steps[0][1]
    n = len(base)
    last = steps[-1][1]
    assert all(rows[:n] == base for _, rows in steps)
    assert len(last) == n + (9 if nine else 0)
    cuts = last[n:n+7]
    tag = key.replace('-', '_')
    ns = 'Erdos151.Integer103.G'+tag
    out = ['import MathProofs.Erdos151.RamseyInteger103', f'namespace {ns}',
           'set_option maxRecDepth 8192\nset_option maxHeartbeats 8000000']
    used, triangles = set(), set()
    proof = []
    for j, (label, rows) in enumerate(steps):
        cert = certs.pop(label)
        verify(rows, cert)
        if j < len(cuts):
            assert rows[:-1] == last[:n+j]
            (lhs, b), (other, c) = rows[-1], cuts[j]
            assert b+c == 1 and dict(lhs) == {x: -a for x, a in other.items()}
        terms, reasons = [], []
        for i, w in cert:
            if i < n:
                used.add(i)
                term, reason = row(base[i]), f'r{i}'
            elif i < n+j:
                term, reason = row(cuts[i-n]), f'c{i-n}'
            elif j < len(cuts):
                assert i == n+j
                term, reason = f'opposite ({row(cuts[j])})', 'neg'
            else:
                triangles.add(i)
                term, reason = row(last[i]), f't{i-n-7}'
            terms.append(f'({term}, {w})')
            reasons.append(reason)
        out.append(f'def cert{j} : List (FRow ℕ × ℤ) :=\n  [' + ',\n   '.join(terms) + ']')
        out.append(f'theorem check{j} : Farkas.check cols cert{j} = true := by decide +kernel')
        args = '⟨'+','.join(reasons+['trivial'])+'⟩'
        if j < len(cuts):
            proof.append(f'  have c{j} : Holds v ({row(cuts[j])}) := by\n'
                         f'    refine (cases_row v _).resolve_right ?_\n'
                         f'    intro neg\n'
                         f'    exact impossible v nn cert{j} check{j} {args}')
        else:
            for i in sorted(triangles):
                proof.append(f'  have t{i-n-7} := triangle{i-n-7} c0 c1 c2 c3 c4 c5 c6')
            proof.append(f'  exact impossible v nn cert{j} check{j} {args}')
    args = [f'    (r{i} : Holds v ({row(base[i])}))' for i in sorted(used)]
    for i in sorted(triangles):
        chain = ' →\n      '.join(f'Holds v ({row(t)})' for t in cuts+[last[i]])
        args.append(f'    (triangle{i-n-7} : {chain})')
    out.append('theorem exclude (v : ℕ → ℤ) (nn : ∀ i ∈ cols, 0 ≤ v i)\n' +
               '\n'.join(args) + ' : False := by\n' + '\n'.join(proof))
    fields = [a.strip()[1:-1] for a in args]
    out.append('structure System (v : ℕ → ℤ) : Prop where\n  '+'\n  '.join(fields))
    out.append('theorem refute (v : ℕ → ℤ) (nn : ∀ i ∈ cols, 0 ≤ v i) (h : System v) : False :=\n'
               '  exclude v nn\n    '+' '.join('h.'+f.split()[0] for f in fields))
    out.append('end '+ns+'\n')
    return '\n\n'.join(out), len(used), len(triangles)


def finish(keys):
    """Apply the contradictions to actual edge counts with an explicit placement premise."""
    imports = ['RamseyEndpoint103']+[f'RamseyInteger103G{i:02}' for i in range(len(keys))]
    systems = ['Integer103.G'+k.replace('-', '_') for k in keys]
    # Give the same index to each variable as in the bit masks of the rows.
    terms = {f'h{i}': f'(neighborsIn A (blank M) (d {i}).val).card' for i in range(8)}
    terms.update({f'u{a}': f'links A (group M (p {a})) (blank M)' for a in range(6)})
    terms.update({f'e{a}{b}': f'links A (group M (p {a})) (group M (p {b}))'
                  for a, b in combinations(range(6), 2)})
    terms.update({f'x{i}{a}': f'(neighborsIn A (group M (p {a})) (d {i}).val).card'
                  for i in range(8) for a in range(6)})
    assert list(terms) == NAMES
    statement = _defs('Floor117Limits', 'Endpoint117')
    start, end = statement.split(':=\n  ', 1)
    assert start.startswith('def Endpoint117 ')
    end = end.replace('ResidualGraph e e Y', 'ResidualGraph 132 132 Y').replace(
        'r.graph M e', 'r.graph M 132').replace('e = 132', '132 = 132').replace('∈ xs', '∈ only132')
    goal = 'layerTest 9 6 30 118 134 Y M false = false'
    assert end.endswith(goal)
    return '\n'.join(f'import MathProofs.Erdos151.{m}' for m in imports) + '''

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

''' + _defs('Endpoint128', 'only132') + '''

namespace Contacts103

def counts (A : SimpleGraph Point) (M : Point → Label)
    (d : Fin 8 ≃ ↥(twice M)) (p : Fin 6 ≃ Fin 6) : List ℕ :=
  [''' + ',\n   '.join(terms.values()) + ''']

def Fits (v : ℕ → ℤ) : Prop :=
  ''' + ' ∨\n  '.join(sys+'.System v' for sys in systems) + '''

theorem impossible (xs : List ℕ) : ¬ Fits (fun i => ↑(xs.getD i 0)) := by
  have nn : ∀ i ∈ Integer103.cols, (0 : ℤ) ≤ ↑(xs.getD i 0) := fun _ _ => by omega
  unfold Fits
  rintro (''' + '|'.join('h' for _ in systems) + ')\n' + '\n'.join(
        f'  · exact {sys}.refute _ nn h' for sys in systems) + '''

/-- Remaining geometric obligations, including the conditional triangle rows. -/
def Placement : Prop :=
  ''' + end[:-len(goal)] + '''layerTest 9 6 30 118 134 Y M false = true →
    ∃ (d : Fin 8 ≃ ↥(twice M)) (p : Fin 6 ≃ Fin 6),
      Fits (fun i => ↑((counts r.graph M d p).getD i 0))

set_option synthInstance.maxSize 2048 in
theorem reduce (placed : Placement) : Endpoint117 132 only132 := by
  intro Y r out M inv listed shape degree pairs budget seven old price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    obtain ⟨d,p,fit⟩ := placed Y r out M inv listed shape degree pairs budget seven old price sat
      upper floor charge contacts ok
    exact (impossible (counts r.graph M d p) fit).elim

end Contacts103
end Erdos151.MarkSums
'''


def main():
    if not __debug__:
        raise SystemExit('checks require assertions')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('target', type=Path, help='existing absolute scratch directory')
    args = ap.parse_args()
    if not args.target.is_absolute() or args.target.resolve().is_relative_to(HERE.parents[2]):
        ap.error('supply a scratch directory outside the checkout')
    certs = json.loads((HERE/'contacts132.json').read_text())
    assert len(certs) == 72
    keys = {key.split("/")[0] for key in certs}
    assert len(keys) == 16
    graphs, order = [], []
    for key, group in groupby(problems(), lambda item: item[0].split('/')[0]):
        keys.remove(key)
        order.append(key)
        text, used, triangles = system(key, list(group), certs)
        name = f'RamseyInteger103G{len(graphs):02}'
        with (args.target/(name+'.lean')).open('xb') as f:
            f.write(text.encode())
        print(name, key, 'base', used, 'triangle', triangles, sha256(text.encode()).hexdigest())
        graphs.append((key[0], triangles))
    assert not keys and not certs
    assert graphs.count(('7', 0)) == 8 and graphs.count(('9', 0)) == 2 and graphs.count(('9', 2)) == 6
    text = finish(order)
    with (args.target/'RamseyPlacement103.lean').open('xb') as f:
        f.write(text.encode())
    print('RamseyPlacement103', sha256(text.encode()).hexdigest())
    print('16 systems, 72 certificates. 10 direct, 6 use two triangle bounds each.')


if __name__ == '__main__':
    main()
