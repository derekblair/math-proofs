"""Decode the checked-in numberings without running the extension generator.

This verifies positive witnesses, interval coverage and ordering. It does
not check that every possible extension occurs. Run cut74.py for that.
"""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import FAMILY, LEAVES, MIDDLE, source


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def numbered(text, pattern, n, e, count):
    tables = {}
    for name, digits in re.findall(pattern, text):
        g = tuple(map(int, digits.split(',')))
        assert name not in tables and len(g) == n
        assert sum(x.bit_count() for x in g) == 2*e
        for i, x in enumerate(g):
            assert 0 <= x < 1 << n and i not in positions(x)
            assert all(g[j] >> i & 1 and not x & g[j] for j in positions(x))
        tables[name] = g
    assert len(set(tables.values())) == len(tables) == count
    return tables


def restore(g, order, base, k, d, t):
    # Source slots in target order. Pull adjacency back to the original
    # slots. The root occupies the last slot after the d spokes.
    q, n = len(base), len(g)
    slots = [(order >> (5*i)) & 31 for i in range(n)]
    assert order >> (5*n) == 0 and sorted(slots) == list(range(n))
    h = [0]*n
    for i, row in enumerate(g):
        h[slots[i]] = sum(1 << slots[j] for j in positions(row))
    assert h[-1] == ((1 << d)-1) << q
    assert tuple(x & ((1 << q)-1) for x in h[:q]) == base
    assert all(x >> q == 1 << d for x in h[q:-1])
    rows = tuple(x ^ (1 << (n-1)) for x in h[q:-1])
    assert sum(x.bit_count() for x in rows) == t
    assert all(x.bit_count() <= k for x in rows)
    assert sorted(rows, key=lambda x: (x.bit_count(), x)) == list(rows)
    return rows


def decode(text, bases, targets, radix=1):
    intervals = defaultdict(dict)
    proofs = {}
    seen = set()
    counts = Counter()
    peak = 0
    for block in text.split('\ntheorem ')[1:]:
        header, body = block.split('\nend ', 1)[0].split(' :=', 1)
        label, spec = header.split(' : ', 1)
        if not label.startswith(('proof', 'part')):
            continue
        kind, rest = spec.split(' ', 1)
        if kind == 'Step':
            tag = label.removeprefix('proof')
            assert tag not in proofs and rest == bases[tag][0]
            proofs[tag] = re.findall(r'part\w+_\d+', body)
            if proofs[tag]:
                continue
            low = high = 0
        else:
            assert kind == ('Part' if radix == 1 else 'Band')
            tag, ix = label.removeprefix('part').split('_')
            rest, lo, hi = rest.rsplit(' ', 2)
            low, high = int(lo), int(hi)
            assert rest == bases[tag][0] and (not high or low < high)
            assert int(ix) not in intervals[tag]
            intervals[tag][int(ix)] = low, high, label
        _, k, d, t, n, _ = rest.split()
        k, d, t, n = map(int, (k, d, t, n))
        tables, digits = re.findall(r'\[([^\]]*)\]', body)
        local = [s.strip() for s in tables.split(',') if s.strip()]
        assert len(local) <= 1024
        previous = ()
        used = set()
        codes = list(map(int, digits.split(','))) if digits else []
        peak = max(peak, len(codes))
        for code in codes:
            order, index = divmod(code, 1024)
            name = local[index]
            used.add(index)
            seen.add(name)
            assert len(targets[name]) == n
            rows = restore(targets[name], order, bases[tag][1], k, d, t)
            key = radix*rows[0] + min(rows[1], radix-1)
            assert low <= key and (not high or key < high)
            assert previous < rows
            previous = rows
            counts[n] += 1
        assert used == set(range(len(local)))
    assert seen == set(targets) and proofs.keys() == bases.keys()
    for tag, names in proofs.items():
        assert len(names) == len(intervals.get(tag, {}))
        end = 0
        for i, name in enumerate(names):
            low, high, label = intervals[tag][i]
            assert low == end and label == name
            assert (high == 0) == (i == len(names)-1)
            end = high
    return counts, intervals, seen, peak


def run():
    text = '\n'.join(p.read_text() for p in sorted(FAMILY.glob('RamseyLocal74*.lean')))
    raw = numbered(text, r'def (raw\d+) : Graph := \[([\d, ]+)\]', 20, 46, 10119)
    targets = numbered(text, r'def (outer\d+) : Good Seven :=\s*⟨\[([\d, ]+)\]', 26, 74, 1625)
    defs = {line for line in text.splitlines() if line.startswith('def inner')}
    for i in range(len(raw)):
        assert f'def inner{i} : Good Inner := ⟨raw{i},proofI{i},Last.proofQ20E46X{i}⟩' in defs
        targets[f'inner{i}'] = raw[f'raw{i}']
    bases = {}
    for q, c in [*LEAVES, *MIDDLE]:
        for i, (name, g) in enumerate((raw if c == 46 else source(q, c)).items()):
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            tag = 'I' + name[3:] if c == 46 else f'Q{q}E{c}X{i}'
            n, e, k, prop = (20, 46, 5, 'Inner') if q < 16 else (26, 74, 6, 'Seven')
            d = n-1-q
            spec = f'{prop} {k} {d} {e-c-d} {n} {name}'
            assert tag not in bases
            bases[tag] = spec, g

    counts, intervals, seen, peak = decode(text, bases, targets)
    assert counts == {20: 247403, 26: 22113}
    print('bases', len(bases), 'split', len(intervals), 'intervals', sum(map(len, intervals.values())))
    print('decoded', sorted(counts.items()), 'targets', len(seen), 'peak list', peak)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    run()
