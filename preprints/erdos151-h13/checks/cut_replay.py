"""Read certificates back from Lean. No imports from other search programs.

Compute the independence number of every induced subgraph by deleting
one vertex or its closed neighborhood. For every group of spokes, test
the unused vertex set against this table, even on partial extensions.
"""
from ast import literal_eval
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re

FAMILY = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151'


@lru_cache(None)
def induced(g):
    alpha = bytearray(1 << len(g))
    masks = [0]
    for s in range(1, len(alpha)):
        v = s.bit_length()-1
        rest = s ^ (1 << v)
        alpha[s] = max(alpha[rest], 1 + alpha[rest & ~g[v]])
        if alpha[s] == s.bit_count():
            masks.append(s)
    return alpha, sorted(masks, key=lambda a: (a.bit_count(), a))


def search(g, k, d, t, *, pairs_only=False):
    alpha, masks = induced(g)
    full = len(alpha)-1
    assert alpha[-1] <= k
    # Bit i of compatible[j] permits masks[i] after masks[j].
    compatible = {}
    for j, a in enumerate(masks):
        available = full ^ a
        compatible[j] = sum(1 << i for i in range(j, len(masks))
                            if alpha[available & ~masks[i]] < k)

    def visit(pool, chosen, budget, groups):
        left = d-len(chosen)
        if not left:
            assert budget == 0
            yield chosen
            return
        while pool:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length()-1
            a = masks[i]
            if a.bit_count()*left > budget:
                return
            if (left-1)*k < budget-a.bit_count():
                continue
            # Distinct spokes can have equal rows. Keep the current mask
            # available if the pair test also permits it after itself.
            eligible = (pool | bit) & compatible[i]
            if left > 1 and not eligible:
                continue
            # For the screen audit retain every pair-compatible leaf.
            if pairs_only:
                yield from visit(eligible, chosen+(a,), budget-a.bit_count(), groups)
                continue
            additions = [(unused & ~a, size+1) for unused, size in groups]
            if any(alpha[unused]+size > k+1 for unused, size in additions):
                continue
            yield from visit(eligible, chosen+(a,), budget-a.bit_count(), groups+additions)

    yield from visit((1 << len(masks))-1, (), t, [(full, 0)])


def verify(g, rows, target, slots):
    q, n = len(g), len(target)
    assert n == q+len(rows)+1
    order = []
    for s in slots.split(', '):
        if s == 'root':
            order.append(n-1)
        else:
            tag, i = s.split()
            assert tag in ('inner', 'spoke')
            i = int(i)
            assert 0 <= i < (q if tag == 'inner' else len(rows))
            order.append(i if tag == 'inner' else q+i)
    assert sorted(order) == list(range(n))

    def edge(x, y):
        if x > y:
            x, y = y, x
        if y < q:
            return g[x] >> y & 1
        if y == n-1:
            return q <= x < y
        return x < q and rows[y-q] >> x & 1

    assert all(target[i] == sum(1 << j for j, y in enumerate(order) if edge(x, y))
               for i, x in enumerate(order))


def numbers(s):
    return tuple(map(int, s.split(', '))) if s else ()


def main():
    sources = [p.read_text() for p in sorted(FAMILY.glob('Ramsey*.lean'))
               if p.stem.startswith(('RamseyCutTo', 'RamseyRowBatch')) or
               p.stem in ('RamseyTightOrders', 'RamseyTightFloors', 'RamseyTightRows',
                          'RamseyTightImages', 'RamseyCutSmall', 'RamseyCutFive', 'RamseyCutSixteen')]
    text = '\n'.join(sources)
    graphs = {name: numbers(row) for name, row in re.findall(
        r'def (graph[\d_]+|core\d+|tight\d+) : List ℕ :=\s+\[([\d, ]+)\]', text)}
    graphs['[]'] = ()
    groups = {name: set(names.split(',')) for name, names in re.findall(
        r'def (group[\d_]+) : Family := \[([^\]]+)\]', text)}
    groups['catalogue'] = {s for s in graphs if s.startswith('core')}
    certs = dict(re.findall(r'def (orders[\d_]+) : List [^\n]+ :=\n  (.*?)\n\n', text, re.S))
    tests = {s: literal_eval(ns) for s, ns in re.findall(
        r'def tests([\d_]+) : List \(ℕ × ℕ\) := (\[.*?\])', text)}
    jobs = [(g, k, d, t, None, target, cert) for g, k, d, t, target, cert in re.findall(
        r': certifies (\S+) (\d+) (\d+) (\d+) (\w+) (\w+) = true', text)]
    jobs += re.findall(r': coversCuts (\w+) (\d+) (\d+) (\d+) (\d+) (\w+) (\w+) = true', text)
    assert len(certs) == len(jobs) and set(certs) == {job[-1] for job in jobs}
    assert set(tests) == {cert.removeprefix('orders') for *_, group, cert in jobs
                          if group == 'catalogue'}
    jobs += [(g, k, d, t, None, None, None) for g, k, d, t in re.findall(
        r': completions (\w+) (\d+) (\d+) (\d+) = \[\]', text)]
    counts, images, empty = Counter(), set(), 0
    for name, k, d, t, n, group, cert in jobs:
        g = graphs[name]
        found = set(search(g, int(k), int(d), int(t)))
        if not found:
            empty += 1
        if not cert:
            assert not found
            continue
        records = re.findall(r'\(\[([\d, ]+)\], (?:([\w]+), )?\[([^\]]+)\]\)', certs[cert])
        assert len(records) == len(found), cert
        tag = cert.removeprefix('orders')
        if tag in tests:
            assert [numbers(r[0]) for r in records] == sorted(found)
            assert set(tests[tag]) <= {(x, x.bit_count()) for x in induced(g)[1]}
            if tag.startswith(('20_44_15_26_', '21_51_15_26_', '21_52_16_32_')):
                assert f'record_chunk_of_valid sub{tag} tuples{tag}_0 valid{tag}_0\n' in text
            else:
                assert f'record_chunk sub{tag} tuples{tag}_0 ' in text
        for row, target, slots in records:
            if n is None:
                assert not target
                target = group
            else:
                assert target in groups[group] and len(graphs[target]) == int(n)
            rows = numbers(row)
            found.remove(rows)
            verify(g, rows, graphs[target], slots)
            counts[int(k)+1] += 1
            if group == 'catalogue':
                images.add(target)
        assert not found
    assert images == groups['catalogue'] and len(images) == 89
    assert counts == {1: 1, 2: 4, 3: 23, 4: 139+8, 5: 369+948, 6: 1495}
    assert len(jobs) == 73+10
    print('searches', len(jobs), 'empty', empty, 'numberings', sum(counts.values()),
          'by cap', sorted(counts.items()), 'catalogue', len(images))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
