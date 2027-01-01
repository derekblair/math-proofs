"""Check the exceptions of pairs100 and derive short miss certificates.

The only inputs are the numbered 25/67 stream and the output of pairs100.
Independent subsets are generated directly, without a maximal-set pivot.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, canonical_order
from full94 import digest
from peel98 import graph
from seven66 import avoiding, maximal, pack


def cover(sets, packs):
    # A j-set needs 9-j misses. Accumulate simultaneous misses in bit
    # planes; remove redundant witnesses in a second, direct pass.
    todo = list(packs)
    chosen = []
    for j in range(6, 0, -1):
        if not todo:
            break
        rows = sorted(set().union(*todo))
        tests = sorted(sets[j])
        avoids = dict(zip(rows, avoiding(rows, tests, 25), strict=True))
        left = []
        used = 0
        for xs in todo:
            plane = [(1 << len(tests))-1] + [0]*(9-j)
            for x in xs:
                for k in range(9-j, 0, -1):
                    plane[k] |= plane[k-1] & avoids[x]
            if not plane[-1]:
                left.append(xs)
            elif not plane[-1] & used:
                bit = plane[-1] & -plane[-1]
                chosen.append((tests[bit.bit_length()-1], j))
                used |= bit
        todo = left
    assert not todo
    hits = [{i for i, xs in enumerate(packs) if j+sum(not m & x for x in xs)>8}
            for m, j in chosen]
    todo = set(range(len(packs)))
    result = []
    while todo:
        i = max(range(len(hits)), key=lambda k: len(todo & hits[k]))
        assert todo & hits[i]
        result.append(chosen[i])
        todo -= hits[i]
    assert all(m in sets[j] for m, j in result)
    assert all(any(sum(not m & x for x in xs)+j>8 for m, j in result) for xs in packs)
    return result


def check(g, banned, eight):
    sets = independent_sets(g, 8)
    assert not sets[8]
    masks = sorted(r for group in sets for r in group if maximal(g, r))
    tags = list(avoiding(masks, sets[7], 25))
    assert [r for r, t in zip(masks, tags) if not t] == banned
    for r in banned:
        # Including r among candidates accounts for repeated copies.
        more = sets[7]+[m for m in sets[6] if not m & r]
        ext = list(avoiding(masks, more, 25))
        assert all(ext) and not any(pack(ext, 7))
    live = [r for r, t in zip(masks, tags) if t]
    packs = [tuple(live[j] for j in ids) for ids in pack([t for t in tags if t], 8)]
    assert bool(packs) == eight
    return sets, packs


def replay(tables, records, full):
    assert digest(records) == '0620b92f02f6460a4e8d1eea1e62b5a3c9104a4ee5a01daf89e0990d0da077e7'
    assert digest(tables) == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
    loops = defaultdict(list)
    eight = set()
    for line in records.read_text().splitlines():
        i, *rest = line.split()
        i = int(i)
        if rest == ['eight']:
            assert i not in eight
            eight.add(i)
        else:
            r, verdict = rest
            assert verdict == 'absent'
            loops[i].append(int(r))
    layouts = {tuple(graph(i)): i for i in range(5)}
    stats = Counter()
    widths = Counter()
    witness = Counter()
    special = eight | loops.keys()
    with tables.open() as f:
        for i, line in enumerate(f):
            if i not in special:
                continue
            g = tuple(map(int, line.split()))
            banned = sorted(loops.get(i, []))
            if full or i in eight:
                sets, packs = check(g, banned, i in eight)
            else:
                # pairs100 already checked every guard and excluded all
                # plain eights. No extra witnesses are needed here.
                sets, packs = [], []
            if packs:
                key, _ = canonical_order(g)
                if key in layouts:
                    index = layouts.pop(key)
                    assert not banned and len(packs) == (4 if index == 0 else 2 if index == 2 else 1)
                    print(i, 'layout', index, flush=True)
                    continue
            tests = cover(sets, packs)
            stats['negative'] += 1
            stats['lists'] += len(packs)
            stats['largest'] = max(stats['largest'], len(packs))
            widths[len(tests)] += 1
            witness.update(j for m, j in tests)
            print(i, 'ban', *banned, 'test', *(m for m, j in tests), flush=True)
    assert i == 613284 and not layouts and stats['negative']+5 == len(special)
    assert stats == dict(negative=2634, lists=5932, largest=124)
    assert widths == {0: 2185, 1: 449} and witness == {6: 449}
    assert Counter(map(len, loops.values())) == {1: 1906, 2: 728} and len(eight) == 454
    print('plain', 613285-len(special), 'guarded', len(loops), 'reserved',
          sum(map(len, loops.values())), 'eight', len(eight), 'overlap',
          len(eight & loops.keys()), file=sys.stderr)
    print('guards per table', sorted(Counter(map(len, loops.values())).items()), file=sys.stderr)
    print('extra tests per negative', sorted(widths.items()), file=sys.stderr)
    print('sizes of extra tests', sorted(witness.items()), file=sys.stderr)
    print(dict(stats), file=sys.stderr)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tables', type=Path)
    parser.add_argument('records', type=Path)
    parser.add_argument('--full', action='store_true',
                        help='reconstruct even the guards leaving no packs')
    args = parser.parse_args()
    replay(args.tables, args.records, args.full)
