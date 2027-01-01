"""Emit a split kernel certificate for one ordinary cut of stream100.

The input index is zero-based in 67.g. Output goes only to new scratch files.
"""
import argparse
from hashlib import sha256
from itertools import islice
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from color102 import DIGEST, masks, no_clique, rows, signature_at
from stream100 import FAMILY, TABLES, color_page, module


def emit(folder, name, deps, body):
    text = module(deps, body.rstrip()).replace('checks/stream100.py', 'checks/cut104.py')
    with (folder / (name + '.lean')).open('xb') as out:
        out.write(text.encode())
    print(name, len(text.encode()), sha256(text.encode()).hexdigest(), flush=True)


def prepare(path, folder, i):
    if not __debug__ or not 0 <= i < TABLES:
        raise ValueError('require assertions and a valid table index')
    if not folder.is_absolute() or folder.resolve().is_relative_to(FAMILY.parents[2]):
        raise ValueError('use an absolute output directory outside the checkout')
    if i in {int(line.split()[0]) for line in Path(__file__).with_name('guards100.txt').read_text().splitlines()}:
        raise ValueError('choose an ordinary table')
    assert sha256(path.read_bytes()).hexdigest() == DIGEST
    with path.open() as f:
        g = list(map(int, next(islice(f, i, None)).split()))
    assert len(g) == 25 and sum(x.bit_count() for x in g) == 134
    ts = rows(g)
    xs = [signature_at(7, a, ts) for a, _ in ts]
    mm = masks(xs)
    nodes, work = [0, 0], [0]
    assert all(xs) and no_clique(mm, (1 << len(xs))-1, 8, nodes, work)
    print('67.g', DIGEST, 'index', i, 'rows', len(ts), 'sevens', sum(s == 7 for _, s in ts),
          'search', *nodes, 'colouring', *work)
    page = color_page(i, g)
    assert f'def sig{i} : List ℕ := [' + ','.join(map(str, xs)) + ']' in page
    prefix, tail = page.split(f'theorem check{i} :')
    emit(folder, 'RamseyRows104', ['RamseyGuard100', 'RamseyColor103'], prefix)
    return xs, mm, tail


def generate(path, folder, i):
    xs, mm, tail = prepare(path, folder, i)
    blocks = [xs[j:j+24] for j in range(0, len(xs), 24)]
    emit(folder, 'RamseyMasks104', ['RamseyRows104', 'RamseyBlocks104'], f"""def blocks{i} : List (List ℕ) := {blocks}

def masks{i} : List ℕ := {mm}

theorem inputs{i} : blocks{i}.flatten = sig{i} := by
  decide +kernel

theorem matrix{i} : (Color104.matrix blocks{i} == masks{i}) = true := by
  decide +kernel

theorem masks_ok{i} : Color103.maskList sig{i} sig{i} = masks{i} := by
  exact Color104.certify inputs{i} (eq_of_beq matrix{i})""")
    table = [mm[j:j+24] for j in range(0, len(mm), 24)]
    goal, cut = tail.split('  decide +kernel\n\n')
    emit(folder, 'RamseyDecision104', ['RamseyMasks104', 'RamseyColor104'], f"""def table{i} : List (List ℕ) := {table}

theorem positions{i} : (List.range sig{i}.length).all
    (fun j => Color104.read table{i} j == masks{i}.getD j 0) = true := by
  decide +kernel

theorem search{i} : Color103.noClique (Color104.lookup sig{i} table{i}) 8
    (2^sig{i}.length - 1) = true := by
  decide +kernel

theorem check{i} :{goal}  exact Color104.of_masks masks_ok{i} positions{i} (by decide +kernel) search{i}

{cut}""")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path, help='path to 67.g')
    parser.add_argument('folder', type=Path, help='existing private scratch directory')
    parser.add_argument('--index', type=int, default=192000)
    args = parser.parse_args()
    generate(args.path, args.folder, args.index)
