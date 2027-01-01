"""Reconstruct every budgeted leaf on the fifteen 18/34 candidates.

Read the plain forward pair search, verify agreement with the separate
colouring search, then find an explicit independent nine for every list.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor_extensions import independent_sets, valid
from full94 import digest
from seven66 import avoiding, maximal


def lists(g, sets):
    # Search the largest masks first, independently of either C++ ordering.
    masks = sorted((m for k in (5, 6, 7) for m in sets[k] if maximal(g, m)),
                   key=lambda m: (-m.bit_count(), -m))
    tags = list(avoiding(masks, sets[7], len(g)))
    later = [sum(1 << j for j in range(i+1, len(masks))
                 if not (tag & tags[j]) and (masks[i] | masks[j]).bit_count() >= 9)
             for i, tag in enumerate(tags)]

    def visit(pool, rows, slack):
        if len(rows) == 8:
            assert sum(r.bit_count() for r in rows) == 54+slack
            yield rows
        else:
            while pool.bit_count() >= 8-len(rows):
                i = (pool & -pool).bit_length()-1
                pool &= pool-1
                left = slack+masks[i].bit_count()-7
                if left < 0:
                    break
                yield from visit(pool & later[i], rows+(masks[i],), left)

    yield from visit((1 << len(masks))-1, (), 2)


def reject(g, rows, sets):
    # The seven-set test is built into the pair search. Take a largest
    # missed independent set among all witnesses of a violation.
    for k in range(6, 0, -1):
        for s in sets[k]:
            empty = [i for i, m in enumerate(rows) if not s & m]
            if len(empty)+k >= 9:
                witness = s | sum(1 << (25+i) for i in empty[:9-k])
                assert witness.bit_count() == 9
                assert all(not (witness & m) for i, m in enumerate((*g, *rows))
                           if witness >> i & 1)
                return k, witness
    raise AssertionError('passing list')


def run(d):
    assert digest(d/'all18.g') == '438ca7a66b879329d9c75154ae55d678cc4d87e4766ba896f3bea418c9f7c4b8'
    trace = (d/'all18.trace').read_text().splitlines(keepends=True)
    assert ''.join(t for t in trace if not t.startswith('candidate ')) == (d/'all18.cnt').read_text()
    assert not (d/'all18.plain').read_bytes() and not (d/'all18.out').read_bytes()
    candidates = [tuple(map(int, t.split()[1:])) for t in trace if t.startswith('candidate ')]
    expected = dict(candidates)
    assert list(expected.items()) == sorted(candidates) and len(expected) == 15
    assert sum(expected.values()) == 124
    sizes = Counter()
    with (d/'all18.g').open('rb') as f:
        for i, line in enumerate(f):
            if i not in expected:
                continue
            g = tuple(map(int, line.split()))
            assert valid(g, 7, 68)
            sets = independent_sets(g, 7)
            found = set()
            for rows in lists(g, sets):
                assert rows not in found
                found.add(rows)
                k, witness = reject(g, rows, sets)
                sizes[k] += 1
                print(i, *rows, witness)
            assert len(found) == expected.pop(i)
    assert not expected and sizes == {6: 124}
    print('tables 15 lists 124 rejected by independent nines, cut sizes',
          sorted(sizes.items()), file=sys.stderr)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('use miss99.py scratch')
    run(Path(sys.argv[1]))
