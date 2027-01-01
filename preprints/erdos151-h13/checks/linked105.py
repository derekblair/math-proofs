"""Three-blank restorations at 131. External, under the inputs of §§876–903.

A restored order-25 pair a,b can realize a floor of 66 or 67 only on a
table in the corresponding numbered family. Use all §901 placements,
recording also the six private edge counts and the blank degree of each
positive vertex left in the table. The index includes every order among
ties of the group sizes. A placement specifies the four remaining marks
in the numbered table.

Test the shorter mark first. If it has length f, removing it, the original
root and its row leaves 39-f vertices. This intermediate graph has
independence cap eight, since the removed mark can be adjoined. Removing
the other mark and its remaining neighbors now leaves the 25 vertices.
The 13-f neighbors form an independent set. Their neighborhoods in the
table are independent, so enlarge each to a maximal independent row. For
each subset of j neighbors the missed vertices cannot contain an
independent (9-j)-set. This necessary condition survives enlargement.

All relevant f are 6 or 7, checked while listing the pairs. Search first
for six rows, then seven if possible. Two rows are compatible if no
independent seven misses both. A surviving diagonal or a search passing
4,500 recursive calls across both targets conservatively allows seven.
For a remaining target r, greedily remove r-1 independent classes of the
compatibility graph. Any solution must use a row outside the classes,
so branch on its first such member. Check every larger subset of any
completed list. Apply this to the raw placements before tie permutations.
A table's result applies to all its placements.

For a pair realized by a placement, let E0 be the sum of its six observed
private edge counts and h0 the total blank degree on its surviving
doubles. Require the observed blank degree of a surviving triple to be t.
Write T for all private edges, tau for the degree of the triple within
Z (zero when absent), and K = E0 + 6(g_a+g_b) - c_a - c_b. By §903,

    T = (6p - sum c + V - W)/2 = 43+8b+d+delta-t+H-tau
    W = 22-4b-delta-2H+tau,    V = 6b-t-tau.

Here b=p-21 and delta=h+2t-6. The private edge degree sum at a and b
counts the eight crossing pairs once and E_ab twice, hence

    E_ab = K - T + v_a + v_b - e_a - e_b.

Bound v_a+v_b between 0 and V, and e_a+e_b between 0 and W. Thus

    K-65-4b-d+t+H <= E_ab <= K-43-2b-d-delta-H.

Also E_ab <= M_ab = 13 minus the saving of the placement. Test a lower
bound on H in these inequalities. Try every possible allocation x of
blank contacts on doubles ab. Use the larger of the lower endpoint and
the §902 price for x, rejecting it if it exceeds either upper bound.
Add E0 and the minimum sum of the other eight prices with h-h0-x contacts
from the recurrence of linked104.py. This cannot exceed the upper bound
(6p - sum c + 5b - t)/2 on T since W >= 0 and tau >= b.

Temporarily price every order-25 pair at 68. A retained placement saves
68 minus its edge count. In the lower bound on H in linked104.py we need
enough savings to reach 11 or less. For a proposed placement credit its
own saving and the greatest available saving on each other pair agreeing
on all common private edge counts and double-to-blank totals. Those
quantities are invariant under either deletion. Discard a placement if
even this optimistic sum is insufficient or if the resulting lower bound
on H fails the preceding private-edge test. Repeat until no change. An
actual family of placements would survive every round by induction.

Use each pair's largest remaining saving independently. Send the resulting
H and A bounds through the row and shared-allocation searches of §903.
This is still only a necessary-condition test. The surviving inventories
need not have realizations, and no finite or formal coverage result follows.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linked104 import bounds, check, profiles, tables66


def census(engine, path):
    digest = sha256()
    with path.open('rb') as source:
        for block in iter(lambda: source.read(1024**2), b''):
            digest.update(block)
    print('67.g', digest.hexdigest(), flush=True)
    assert digest.hexdigest() == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
    raw = {}
    for e in (66, 67):
        with path.open('rb') as source:
            kwargs = {'input': tables66()} if e == 66 else {'stdin': source}
            raw[e] = subprocess.check_output([engine, str(e)], **kwargs)
    return raw


def index(raw):
    print('edges tables quadruples placements allow-six allow-seven keys')
    old = {}
    data = bytearray()
    for e, total, leaves, size, keys in (
            (66, 21493, 56589545, 875, 436),
            (67, 613285, 1574090642, 100381, 9605)):
        digest = {66: 'f9f4b3987e537030a77ecf867cf59079e14180a9b77bb2201c84f9b0fa526325',
                  67: '484a275a8ec92926e38b0ee72fc1d5d0fd34c0bec7e9bb165049e4c6312bee54'}
        assert sha256(raw[e]).hexdigest() == digest[e]
        rows = raw[e].splitlines()
        assert rows.pop() == f'counts {total} {leaves} {size}'.encode()
        assert len(rows) == size
        data.extend(f'{size}\n'.encode())
        records = set()
        allowed = Counter()
        for row in rows:
            data.extend(row+b'\n')
            cap, d, *v = map(int, row.split())
            assert 5 <= cap <= 7 and 0 <= d <= 2
            allowed[cap] += 1
            groups, c, tags = v[:4], v[4:8], v[14::2]
            assert len(tags)+sum(groups) == 18 and len(v) == 14+2*len(tags)
            for order in permutations(range(4)):
                g = tuple(groups[j] for j in order)
                if g != tuple(sorted(g)):
                    continue
                contacts = tuple(c[j] for j in order)
                masks = tuple(sorted(sum(((m >> j) & 1) << k for k, j in enumerate(order))
                                     for m in tags))
                records.add(((g, masks), d, contacts))
        assert len(records) == keys
        old[e] = records
        print(e, total, leaves, size, allowed[6]+allowed[7], allowed[7], keys, flush=True)
    return old, data


def inputs(records):
    for p, prior in ((21, 84927), (22, 109185)):
        sizes = (3,)*(p-21)+(2,)*(52-2*p)
        data = bytearray()
        count = 0
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) != p:
                continue
            for labels in profiles(groups, sizes):
                old = Counter()
                check(groups, labels, p, old)
                if not old[1]+old[2]:
                    continue
                cases = list(bounds(groups, labels, p, records))
                count += len(cases)
                for row in [(len(cases), *groups, *labels), *cases]:
                    data.extend((' '.join(map(str, row))+'\n').encode())
        assert count == prior
        yield p, count, data


def compare(engine, previous, preamble, cases):
    print('private old-alternatives new-alternatives one-six two-sixes after §879, row bounds, common allocation')
    for p, count, data in cases:
        # The first pass is byte-identical to the input of linked104.
        expected = {21: '8cb4c6f76620a2af63dc42b02e988e6130cea5a475c844fb7eab2169c73434a4',
                    22: 'f7fa1f0477c040f764f0426a73aca8fec94e406f95143f0cbc24edb24f015f5d'}
        assert sha256(data).hexdigest() == expected[p]
        refined = subprocess.check_output([engine, str(p)], input=preamble+data)
        counts = subprocess.check_output([previous, str(p)], input=refined).split()
        result = tuple(map(int, counts))
        alternatives = refined.count(b'\n')-sum(result[:2])
        print(p, count, alternatives, *result, flush=True)
        assert (alternatives, *result) == {
            21: (4998, 245, 324, 0, 0, 0, 0),
            22: (514, 324, 174, 0, 0, 0, 0)}[p]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    current, previous, path = (Path(a).resolve() for a in sys.argv[1:])
    print('External record comparison, no Lean decisions.')
    records, preamble = index(census(current, path))
    compare(current, previous, preamble, inputs(records))
