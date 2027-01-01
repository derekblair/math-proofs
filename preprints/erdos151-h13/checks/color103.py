"""Replay four colour cut pages from a directory containing 67.g.

    python3 -IB color103.py "$prior" --smoke "$fresh/gen/RamseySmoke103.lean"

Optional outputs go to new files outside the checkout. This script runs
no Lean. Its small synthetic graph is separate from the 25/67 tables.
"""
import argparse
from ast import literal_eval
from hashlib import sha256
from itertools import islice
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from color102 import DIGEST, masks, no_clique, signature_at
from floor_extensions import canonical, canonical_order, independent_sets
from full94 import digest
from guards100 import check as check_ban
from peel98 import graph
from seven_extensions import maximal
from stream100 import FAMILY, LAYOUTS, PAGE_SIZE, color_page, cut, generate, module

# The hashes use stream100's stem + LF + source convention.
PAGES = {
    0: 'fb1b4e83df9cc046d1ef62b58e546f12d86bf5a74ef9c0a493e25b9cac906cc3',
    34: '8e393e33ed52b68b5a8fa846674088e7d6019587ad21518d9e115d1317ff22d5',
    1354: '38ee93959922c043decf2e9010be43d7f807fca51b06fe22e21a948eb6b567c9',
    25553: '371ab05d6ffa69a1d688c1850c7c1fe69a1313d17b696d7e5eb16da2e483ba13',
}


def smoke():
    # K₇,₇ has just the two sides as maximal rows, with signatures 2 and 1.
    body = color_page(0, [16256]*7 + [127]*7) + """
theorem rejectPair : Color103.listCheck 2 sig0 = false := by decide +kernel
theorem rejectZero : Color103.listCheck 8 [0] = false := by decide +kernel
theorem rejectWide : Color103.noClique (fun _ => 0) 8 (2^1024) = false := by decide +kernel
"""
    return module(['RamseyGuard100', 'RamseyColor103'], body).encode()


def replay(prior, page):
    outputs = []
    generate(lambda name, code: outputs.append((name, code)), None, prior, True, page)
    [(name, code)] = outputs
    assert name == f'RamseyOut100P{page}'
    h = sha256((name + '\n' + code).encode()).hexdigest()
    assert h == PAGES[page], (name, h)
    lo, hi = 24*page, min(24*(page+1), 613285)
    ordinary = [i for i in range(lo, hi) if i not in (839, 32502)]
    cuts = re.findall(r'^def cut(\d+) : Good Settled :=\n  (.+)$', code, re.M)
    assert [int(i) for i, _ in cuts] == list(range(lo, hi))
    literals = {}
    for key in ('ts', 'sig'):
        defs = re.findall(rf'^def {key}(\d+) : List .+ := (.+)$', code, re.M)
        assert [int(i) for i, _ in defs] == ordinary
        literals[key] = {int(i): literal_eval(text) for i, text in defs}

    count = 0
    with (prior/'67.g').open() as f:
        for (index, proof), line in zip(cuts, islice(f, lo, hi), strict=True):
            i, g = int(index), list(map(int, line.split()))
            assert len(g) == 25 and sum(x.bit_count() for x in g) == 134
            # Enumerate independent subsets directly instead of using the
            # generator's descending walk. Keep bit positions for smaller rows.
            sets = independent_sets(g, 8)
            assert not sets[8]
            ts = sorted((m, k) for k, group in enumerate(sets) for m in group if maximal(g, m))
            xs = [signature_at(7, a, ts) for a, _ in ts]
            assert 0 < len(ts) < 1024
            if i == 839:
                assert [a for (a, _), x in zip(ts, xs) if not x] == [12770]
                assert 'excluded (g :=' in proof and '[12770] []' in proof
                check_ban(g, [12770], False)
                continue
            assert all(xs)
            ok = no_clique(masks(xs), (1 << len(xs))-1, 8, [0, 0], [0])
            if i == 32502:
                assert not ok and canonical(g) == canonical(graph(0))
                assert 'Guard100.positive (g := Positive97.graph0)' in proof
                continue
            assert ok and ts == literals['ts'][i] and xs == literals['sig'][i], i
            assert f'Color103.spokeCheck_of_lists sigs{i} check{i}' in proof
            count += len(xs)
    print(name, lo, hi-1, len(cuts), len(ordinary), count, len(code.encode()), h)
    return len(ordinary), count


def layouts(prior):
    """Read the five actual declarations. Check the change of numbering too."""
    path = prior/'67.g'
    assert digest(path) == DIGEST
    body = []
    with path.open() as f:
        for i, line in enumerate(f):
            if i not in LAYOUTS:
                continue
            g = list(map(int, line.split()))
            left, a = canonical_order(g)
            right, b = canonical_order(graph(LAYOUTS[i]))
            assert left == right and len(g) == 25
            p = [b[a.index(x)] for x in range(25)]
            inv = [p.index(x) for x in range(25)]
            page = []
            cut(lambda _, src: page.append(src), path, Path(__file__).with_name('guards100.txt'),
                page=i//PAGE_SIZE)
            decl, = re.findall(rf'^def cut{i} : Good Settled :=\n  .+$', page[0], re.M)
            body.append(decl)
            body.append(f"""def relabel{i} : Fin 25 ≃ Fin 25 where
  toFun x := ({p} : List (Fin 25)).getD x.val 0
  invFun x := ({inv} : List (Fin 25)).getD x.val 0
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem layout{i} : ∀ x y : Fin 25,
    bitGraph 25 {g} x y =
    bitGraph 25 cut{i}.1 (relabel{i} x) (relabel{i} y) := by decide +kernel""")
    assert len(body) == 10
    return module(['RamseyGuard100'], '\n\n'.join(body))


def main():
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prior', type=Path, help='directory containing 67.g')
    parser.add_argument('--smoke', type=Path, help='new absolute path for RamseySmoke103.lean')
    parser.add_argument('--layouts', type=Path, help='new absolute path for RamseyLayouts103.lean')
    args = parser.parse_args()
    if args.layouts:
        if not args.layouts.is_absolute() or args.layouts.resolve().is_relative_to(FAMILY.parents[2]):
            parser.error('use a new absolute scratch file outside the checkout')
        text = layouts(args.prior).encode()
        with args.layouts.open('xb') as f:
            f.write(text)
        print('RamseyLayouts103.lean sha256', sha256(text).hexdigest())
    if args.smoke and (not args.smoke.is_absolute() or args.smoke.resolve().is_relative_to(FAMILY.parents[2])):
        parser.error('use a new absolute scratch file outside the checkout')
    assert digest(args.prior/'67.g') == DIGEST
    print('External Python replay only. No Lean decisions.')
    print('67.g', DIGEST)
    print('module first last cuts ordinary signatures bytes sha256(stem+LF+source)')
    counts = [replay(args.prior, page) for page in PAGES]
    assert sum(n for n, _ in counts) == 83
    print('83 ordinary tables passed no_clique(8),', sum(k for _, k in counts), 'signatures checked')
    print('839 ban 12770 passed, 32502 matched layout 0 and failed no_clique(8)')
    source = smoke()
    h = sha256(source).hexdigest()
    assert h == 'b5ffc546c4955e302ad8dcf6aa4aac44b1221c1dbb85c5e1e42e020f997f5425'
    if args.smoke:
        with args.smoke.open('xb') as f:
            f.write(source)
    print('synthetic RamseySmoke103.lean sha256', h)


if __name__ == '__main__':
    main()
