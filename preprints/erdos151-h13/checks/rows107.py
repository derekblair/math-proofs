"""Two blanks, 41 incidences and 131 edges. External necessary conditions.

The gap in the degree budget is one. Write v for the unique vertex below
its cap, T for the vertices below eight and b for the sixes. Use the cut
and no-copy hypotheses in §862, including the floor at degree six. Thus
every vertex of T has a neighbor in T, each eight sees at least two
units of loss and all degrees are at least six. The labels in T consist
of the doubles and triples, plus v if blank or private. The loss q at a
vertex of T is the positive part of label size minus one, plus [x=v].
There are p-23 triples. Only p=23,24 occur in this test.

Let L(x) be total loss on neighbors. Summing in reverse gives 70-2b,
so excess E on the eights equals 22-4b minus the sum of L on T.
For each pair of marks the floor at order n=38-|union| gives

    M >= 10 + gain(n) - [v in union]

by §192, where gain is the floor less 9n-160. Use §§872, 926 and the
new order 24–26 checks. The two rows at order 25 never both have length
eight (checked on every inventory), so six neighbors suffice.

For a mark a, first add its five prices. Subtract the degree sum on its
row and twice the number of eights there. Add two for blank contacts
and one if the spare vertex misses a. The result is need[a]. Indeed a
neighbor y contributes 1 + q(y) - [y blank] - [y=v] to the sum of M,
with zero loss on eights. Each blank sees each row, and v sees each row
whose mark it misses. These charges apply twice if v is itself blank.
Consequently need[a] less the load on T in that row is at most its
private excess. Positive parts sum to at most E.

For v nonblank both blanks have degree eight. Write d for the edge on
the blanks and K for their contacts to v. Summed across marks the two
blank contacts contribute at least 20-2d-K, while v contributes exactly
8-q(v)+L(v)-K. Since d+K <= 2 by triangle freedom, their sum exceeds
the basic allowance 12 + 6 - |label(v)| by at least 6 + L(v). Use this
on the signed sum of the six shortfalls.

Try every triangle-free graph within budget on T with disjoint labels
on edges and no isolates. The optional early test reserves one unit per
isolate outside a row. Each such unit will be spent outside that row and
cannot pay for it. A second run omits this pruning. The last check uses
the common neighbor requirement of the layer for disjoint nonedges.
For each six x, a witness outside T seeing x and j other required
vertices pays at least j units of excess. Count each target once.
"""
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import profiles


def representatives(p):
    groups = (3,)*(24-p) + (4,)*(p-18)
    sizes = (3,)*(p-23) + (2,)*(55-2*p)
    assert len(groups) == 6 and len(sizes)+p == 32 and sum(sizes)+p == 41
    # Lexicographic representatives from §183 may repeat a mark orbit.
    # Retain the first. Check the orbit count also by enumerating all
    # subsets of pair labels directly, with the triple chosen first.
    moves = [f for f in permutations(range(6)) if tuple(groups[i] for i in f) == groups]
    seen, reps = set(), []
    count = 0
    for labels in profiles(groups, sizes):
        count += 1
        key = tuple(sorted(labels))
        if key in seen:
            continue
        reps.append((*groups,*labels))
        for f in moves:
            seen.add(tuple(sorted(sum(1<<f[i] for i in range(6) if m>>i&1) for m in labels)))
    assert (count,len(reps)) == {23:(372,29),24:(451,68)}[p]
    print('private, inventories, orbits, labelled', p, count, len(reps), len(seen), flush=True)
    return reps, seen


def all_labels(p, seen):
    from itertools import combinations
    pairs = [m for m in range(64) if m.bit_count() == 2]
    triples = [m for m in range(64) if m.bit_count() == 3] if p == 24 else [0]
    # Two equal doubles are impossible since at least one end has a full group.
    actual = set()
    for t in triples:
        for ds in combinations(pairs, 9 if p == 23 else 7):
            labels = ds if not t else (*ds,t)
            if t and sum(m&t == m for m in ds) >= 2:
                # Two such pairs share a mark. Its full group, those
                # two doubles and the triple are seven on three marks.
                continue
            if all(6 <= 4-(p == 23 and i == 0)+sum(m>>i&1 for m in labels) <= 8
                   for i in range(6)):
                actual.add(tuple(sorted(labels)))
    # Recheck §183's slot bound on every labelled candidate. For one
    # row its supported entries on K have size at most 3+|K|.
    for labels in actual - seen:
        assert any(4-(p == 23 and i == 0) + sum(bool(m>>i&1) and not m&~k for m in labels)
                   > 3+k.bit_count() for i in range(6) for k in range(64) if k>>i&1)
    assert seen <= actual


def missing(record):
    v, excess, *data = record
    labels, adj = data[::2], data[1::2]
    assert len(labels) == len(adj) == 9 and excess == 1
    assert all(m.bit_count() == 2 for m in labels)
    assert adj[v].bit_count() == 1 and sum(x.bit_count() for x in adj) == 16
    targets = [i for i in range(len(labels)) if not labels[v]&labels[i]
               and not adj[v]>>i&1 and not adj[v]&adj[i]]
    assert len(targets) == 3 > excess
    return excess,len(targets)


def run(executable):
    rows = []
    for p in (23,24):
        reps, seen = representatives(p)
        all_labels(p, seen)
        rows.extend((p,*r) for r in reps)
    source = ''.join(' '.join(map(str,r))+'\n' for r in rows).encode()
    print('input', sha256(source).hexdigest(), flush=True)
    previous = None
    for opts in ([], ['--full']):
        data = subprocess.check_output([executable,*opts],input=source)
        counts, candidates = {}, []
        for line in data.splitlines():
            tag,*raw = line.split()
            rec = tuple(map(int,raw))
            if tag == b'candidate':
                candidates.append(rec)
            else:
                assert tag == b'counts'
                p,k,*rest = rec
                assert (p,k) not in counts
                counts[p,k] = tuple(rest)
        assert len(counts) == 6 and len(set(candidates)) == len(candidates) == 12
        result = ({key:(c[0],*c[2:]) for key,c in counts.items()}, candidates)
        assert previous is None or result == previous
        previous = result
        print('full' if opts else 'pruned', sha256(data).hexdigest())
        print('private spare-size cases leaves row-test sum-test common-neighbor')
        for key,c in sorted(counts.items()):
            assert c[-1] == 0
            print(*key,*c)
        print('excess and missing targets', sorted(Counter(map(missing,candidates)).items()), flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB rows107.py /path/to/rows107')
    run(Path(sys.argv[1]).resolve())
