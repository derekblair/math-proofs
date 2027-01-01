"""Generate the last cut page using columns and partial colourings."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
from itertools import islice
import io
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from color102 import DIGEST, rows, signature_at
from paint104 import render
from stream100 import FAMILY, PAGE_SIZE, TABLES, color_page, cut, module

PAGE = (TABLES - 1) // PAGE_SIZE
START = PAGE * PAGE_SIZE


def emit(folder, name, deps, body):
    data = module(deps, body).replace('checks/stream100.py', 'checks/page104.py').encode()
    with (folder / (name + '.lean')).open('xb') as out:
        out.write(data)
    print(name, len(data), sha256(data).hexdigest(), flush=True)


def certify(i, g, witness):
    ts = rows(g)
    xs = [signature_at(7, a, ts) for a, _ in ts]
    assert len(g) == 25 and sum(x.bit_count() for x in g) == 134 and all(xs)
    stats = Counter()
    with redirect_stdout(io.StringIO()):
        tree = render(witness, xs, 8, stats)
    original = color_page(i, g)
    prefix, rest = original.split(f'theorem map{i} :')
    head, rest = rest.split('  decide +kernel\n\n', 1)
    sigs, _ = rest.split(f'theorem check{i} :')
    assert 'def sig' + str(i) + ' : List ℕ := [' + ','.join(map(str, xs)) + ']' in prefix
    base = signature_at(7, 0, ts)
    cols = [(1 << j, signature_at(7, 1 << j, ts)) for j in range(25)]
    ids = [[j for j in range(25) if a >> j & 1] for a, _ in ts]
    return prefix + f"""def columns{i} : List (ℕ × ℕ) := {cols}

def factors{i} : List (List ℕ) := {ids}

theorem map{i} :{head}  exact Columns104.correct (base := {base}) (cs := columns{i}) (ids := factors{i})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

{sigs}def tree{i} : Paint104.Tree :=
  {tree}

theorem paint{i} : Paint104.check 8 sig{i} tree{i} = true := by
  decide +kernel

theorem ordinary{i} : spokeCheck 7 8 {g} = true :=
  Paint104.spoke sigs{i} (by decide +kernel) paint{i}"""


def generate(path, folder):
    if not __debug__ or not folder.is_absolute() or folder.resolve().is_relative_to(FAMILY.parents[2]):
        raise ValueError('require assertions and an absolute scratch directory outside checkout')
    assert sha256(path.read_bytes()).hexdigest() == DIGEST
    # Start from the original complete page. Preserve each declaration and
    # its graph literal, replacing just the decision by a separate proof.
    default = {}
    guards = Path(__file__).with_name('guards100.txt')
    page, = cut(default.__setitem__, path, guards, page=PAGE)
    assert page == 'RamseyOut100P25553'
    with path.open() as f:
        lines = list(islice(f, START, None))
    payload = Path(__file__).with_suffix('.jsonl').read_bytes()
    witnesses = payload.splitlines(keepends=True)
    assert len(lines) == len(witnesses) == TABLES - START == 13
    print('67.g', DIGEST, 'page', PAGE, 'witnesses', sha256(payload).hexdigest())
    deps, cuts, old = [], [], []
    for i, (line, data) in enumerate(zip(lines, witnesses), START):
        g = list(map(int, line.split()))
        name = f'RamseyTail104I{i}'
        emit(folder, name, ['RamseyGuard100', 'RamseyColumns104', 'RamseyPaint104'],
             certify(i, g, json.loads(data)))
        deps.append(name)
        graph = '[' + ','.join(line.split()) + ']'
        stem = f'def cut{i} : Good Settled :=\n  ⟨{graph}, .inl '
        old.append(stem + '(by decide +kernel)⟩')
        cuts.append(stem + f'ordinary{i}⟩')
    assert default[page] == module(['RamseyGuard100'], '\n\n'.join(old))
    emit(folder, page, deps, '\n\n'.join(cuts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graphs', type=Path)
    parser.add_argument('folder', type=Path)
    args = parser.parse_args()
    generate(args.graphs, args.folder)
