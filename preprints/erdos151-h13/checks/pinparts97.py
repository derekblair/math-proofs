"""Emit a serial Lean replay of one positive price certificate or their join.

Compile the names printed by --write in order. --check compares their
source bytes. The output directory is a private module root.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pin97 import FAMILY, HERE, NS, independent_sets, literal, maximal, replay, run


def sources(i):
    stem = f'RamseyPin97Q{i}'
    data = json.loads((HERE / 'pin97.json').read_text())[i-1]
    price, ps = run(i, data)
    out = StringIO()
    with redirect_stdout(out):
        replay(i, price, ps)
    text = out.getvalue()
    previous = stem + 'Valid'
    end = f'end {NS}\n'
    yield previous, text.split(f'theorem bound{i}')[0] + end
    header = text[text.index('namespace '):text.index('def charge')]
    keep = 'keep2' if i == 2 else f'rows{i}_0'
    g = literal((FAMILY / 'RamseyPositive97.lean').read_text(), f'graph{i}')
    masks = sorted(m for group in independent_sets(g, 7) for m in group if maximal(g, m))
    block = 96
    names = []
    for j, start in enumerate(range(0, len(masks), block)):
        name = f'pool{i}_{j}'
        names.append(name)
        rows = masks[start:start+block]
        entries = [f'({m},{m.bit_count()})' for m in rows]
        body = f'import {previous}\n' + header
        if j == 0:
            body += f'def check{i} (z : ℕ × ℕ) : Bool :=\n  let p := price z.1 charge{i}\n'
            body += f'  decide ({price} ≤ p ∧ (z.1 ∈ {keep} ∨ allowance 7 charge{i} < 7*{price}+p))\n\n'
        body += f'def {name} : List (ℕ × ℕ) :=\n  [' + ',\n   '.join(
            ', '.join(entries[k:k+6]) for k in range(0, len(entries), 6)) + ']\n\n'
        body += f'theorem checked_{name} : {name}.all check{i} = true := by decide +kernel\n\n'
        previous = stem + f'Part{j:02}'
        yield previous, body + end
    body = f'import {previous}\n' + header
    body += f'theorem pool{i} : rows graph{i} =\n    ' + ' ++ '.join(names) + ' := by decide +kernel\n\n'
    body += f'theorem bound{i} : restrict7 graph{i} {keep} charge{i} {price} = true := by\n'
    body += f'  change (rows graph{i}).all check{i} = true\n  rw [pool{i}]\n'
    body += '  simp only [List.all_append,' + ',\n    '.join(
        'checked_' + name for name in names) + '] <;> rfl\n\n'
    body += text[text.index(f'theorem covered{i}'):]
    yield stem + 'End', body + f'#print axioms {NS}.covered{i}\n'


def join():
    imports = ''.join(f'import RamseyPin97Q{i}End\n' for i in range(1, 5))
    yield 'RamseyPin97Join', imports + f"""import MathProofs.Erdos151.RamseyFour97

namespace {NS}

theorem cover_with_zero {{outside : Family}}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : outside.all other = true) (zero : Covered graph0) : Cover67 :=
  cover_of_four floor known negative zero covered1 covered2 covered3 covered4

#print axioms cover_with_zero
end {NS}
"""


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['1', '2', '3', '4', 'join'])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', type=Path)
    mode.add_argument('--check', type=Path)
    args = parser.parse_args()
    for name, src in (join() if args.case == 'join' else sources(int(args.case))):
        path = (args.write or args.check) / (name + '.lean')
        if args.write and not path.exists():
            with path.open('x', encoding='utf-8') as file:
                file.write(src)
        assert path.read_bytes() == src.encode(), path
        print(name)
