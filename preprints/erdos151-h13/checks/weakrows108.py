"""Recheck §§933–940 without a deletion floor at degree six.

Use the same inventories, restoration floors, individual row needs and
signed sum as rows107.py. With the two floors in §931, §932 gives at
most two sixes. The argument of weak106.py gives minimum degree six.
Sevens still have a neighbor below eight. Sixes need not have
one, so the search may advance past an isolated six and reserves no
future load for it. The witness charge of §940 applies even then.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rows107 import all_labels, missing, representatives


def check(record):
    v, excess, *data = record
    labels, adj = data[::2], data[1::2]
    assert len(labels) == len(adj) == 9 and 0 <= v < 9
    assert all(m.bit_count() == 2 for m in labels)
    # Every surviving record has p=23 and a spare double. Recount the
    # low graph and the excess directly from the emitted adjacency rows.
    vertices = set(range(9))
    neighbors = [{j for j in vertices if r >> j & 1} for r in adj]
    for i, ns in enumerate(neighbors):
        assert i not in ns and 0 <= adj[i] < 1 << 9
        assert ns == {j for j in vertices if i in neighbors[j]}
        assert all(not labels[i] & labels[j] and not ns & neighbors[j] for j in ns)
        assert int(i != v) <= len(ns) <= 7 - (i == v)
    assert excess == 18 - sum(len(ns) + (v in ns) for ns in neighbors)
    targets = {j for j in vertices - neighbors[v] - {v}
               if not labels[v] & labels[j] and not neighbors[v] & neighbors[j]}
    assert len(targets) > excess
    if neighbors[v]:
        assert missing(record) == (excess, len(targets))
    return len(neighbors[v]), excess, len(targets)


def run(executable):
    rows = []
    for p in (23, 24):
        reps, seen = representatives(p)
        all_labels(p, seen)
        rows.extend((p, *r) for r in reps)
    source = ''.join(' '.join(map(str, r)) + '\n' for r in rows).encode()
    digest = sha256(source).hexdigest()
    assert digest == 'b4bebbbb67e057f284e6d08c01d0d166b61c471cbc59d837a9ca3fd1b5684288'
    print('input', digest, flush=True)
    previous = None
    for opts, leaves in [
        ([], (135428, 5686621, 105537, 702, 133672, 1746)),
        (['--full'], (72080536, 140319272, 3117954, 3382196, 6863523, 201788)),
    ]:
        data = subprocess.check_output([executable, '--two-floors', *opts], input=source)
        counts, candidates = {}, []
        for line in data.splitlines():
            tag, *raw = line.split()
            record = tuple(map(int, raw))
            if tag == b'candidate':
                candidates.append(record)
            else:
                assert tag == b'counts'
                p, k, *rest = record
                assert (p, k) not in counts
                counts[p, k] = tuple(rest)
        summary = {key: (c[0], *c[2:]) for key, c in counts.items()}
        assert summary == {
            (23, 0): (29, 0, 0, 0), (23, 1): (174, 39507, 0, 0),
            (23, 2): (261, 2346, 38, 0), (24, 0): (68, 0, 0, 0),
            (24, 1): (408, 0, 0, 0), (24, 2): (476, 0, 0, 0),
        }
        assert tuple(counts[key][1] for key in sorted(counts)) == leaves
        assert len(candidates) == len(set(candidates)) == 38
        assert previous is None or candidates == previous
        previous = candidates
        checks = Counter(map(check, candidates))
        assert checks == {(0, 2, 4): 26, (1, 1, 3): 12}
        print('full' if opts else 'pruned', sha256(data).hexdigest())
        print('private spare-size cases leaves row-test sum-test common-neighbor')
        for key, c in sorted(counts.items()):
            print(*key, *c)
        print('degree in T, excess and missing targets', sorted(checks.items()), flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB weakrows108.py /path/to/rows107')
    run(Path(sys.argv[1]).resolve())
