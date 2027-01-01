"""Joint blank contacts at 131 after §§876–889. External check only.

Supply the linked104 executable and the §864–869 stream 67.g. The cut,
placement and common-neighbor hypotheses remain separate inputs.

Derivation of the test in linked104.cpp
--------------------------------------
Let b = p-21, so Z has 10-b members including b triples. Fix the d edges
on the three blanks by count only. Write c_a for contacts from blanks to
private group P_a, t for those to the triple (zero if absent), and h for
those to doubles. Thus 24 = 2d + sum c + t + h. No vertex sees more than
3-[d>0] blanks by triangle freedom. The blank excess over two units per
vertex is delta = h+2t-6, so the private excess is

    W = sum e_a = B - sum of loads in Z,    B = 22-4b-delta.

Write F, F_a and A_a as in §878 with the increased gains below. The pair
surplus of §193 requires H >= F-27+2b+6+delta-d, since sum i(x)d(x) is
8p+14(10-2b)+18b. Twice H is the total load in Z plus tau, the number
of edges at the triple there. Thus H <= 11 by §873.

Let E_ij count edges between P_i and P_j. If r doubles on that pair have
x blank contacts together, E_ij >= g_i+g_j+r-5 by §35. Indeed, delete
one end of each private edge and adjoin the r doubles. For r positive
some double meets m <= floor(x/r) blanks. Apply §66 at either full group.
Delete those m blanks. The other blanks and these two private groups have
independence cap four, since the double can be adjoined. At order v the
graph needs the cap-four floor in private_rows.py and minimum degree v-9
by §60. It has at most min(d, floor((3-m)^2/4)) blank edges. For each
full group at least m of the c contacts were deleted. These inequalities
give price(i,j,r,x,d,c) upon minimizing over possible m.

Let J be the minimum sum of pair prices with h blank contacts distributed
among doubles, and J_a(u) the corresponding minimum over pairs incident
with a using u contacts there. The dynamic program starts with cost zero
for zero contacts and infinity otherwise. For each pair and budget w take
the least previous cost at w-x plus the price at x, for every allowed x.
The two kinds of minimum need not come from a common assignment.

Write v_a for contacts from the triple to P_a. They total 6b-t-tau, are
at most g_a and vanish on its own marks. Private degree counting gives

    e_a = 6g_a - c_a + v_a - sum_j E_aj,
    W <= 6p - sum c + 6b - t - tau - 2J.

In the first equality the triple contributes a second unit to the load.
Let L_a be the load summed on Z_a and t_a=t on marks of the triple,
zero otherwise. The blank contacts with the entire row number c_a+t_a+u,
at least three. Keeping this actual count in §876 gives

    e_a + L_a >= A_a + c_a+t_a+u-3.
    L_a + v_a >= A_a - 6g_a + c_a + min_u (J_a(u) + c_a+t_a+u-3),

where 0 <= u <= h and c_a+t_a+u >= 3. The first inequality also gives
D_a = max(0,A_a+max(0,c_a+t_a-3)-L_a) <= e_a. Apply §888 with these D_a.
If t=0 no blank can pay for a missing common neighbor at the triple.

Search the graphs as in §889. For a partially chosen graph each isolate
still needs at least one unit. An undecided edge has at most one end in
any row, so can raise its L_a by at most half the edge cost without a
triple or two thirds with one. A future edge at the triple costs three.
These optimistic bounds can only admit extra witnesses. Surviving counts
are for necessary conditions, not realizations on 34 vertices.

One common allocation at each completed graph
---------------------------------------------
Write V = 6b-t-tau for the sum of v_a. The total R of M_ij minus its
pair floors is H-(F-27+2b+6+delta-d) by §193. Distribute h among all
fifteen pairs, with 0 <= x_ij <= r_ij (3-[d>0]) for r_ij copies. Let
u_a be the incident sum of x and p_ij the preceding price at x_ij.
The private degree identity now fixes the total surplus over prices,

    S = (6p - sum c + V - W)/2 - sum p_ij >= 0.

Put U_a = 6g_a-c_a-sum_j p_aj and T_a = A_a+c_a+t_a+u_a-3-L_a.
At most S extra private edges touch a. The actual incident pair surplus
is e_a-T_a by counting neighbor labels in §194, and is between 0 and R.
Therefore

    U_a+v_a-S <= e_a <= U_a+v_a,   T_a <= e_a <= T_a+R.

Let k_a be g_a off the triple and zero elsewhere, all zero without a
triple. With l_a = max(0,T_a,U_a-S) and w_a = min(T_a+R,U_a+k_a),
require l_a <= w_a. Their sums must enclose W and the §888 test applies
with l_a in place of D_a. Likewise V must lie between the sums of
max(0,l_a-U_a) and min(k_a,w_a+S-U_a). For pruning, use the minimum
price on unassigned pairs, c_a+t_a+u_a >= 3 and -R <= T_a <= W.
Stop at the first allocation passing these necessary conditions.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint95profiles import project
from endpoint100 import FAMILY
from linked100 import MARKS, PAIRS, check, profiles
from private_rows import distributions


def tables66():
    data = bytearray()
    total = 0
    for path in sorted(FAMILY.glob('RamseyLocal66Spoke[0-9]*.lean')):
        for index, raw in re.findall(r'def table(\d+) : Good Test66 :=\s*⟨\[([\d, ]+)\]',
                                     path.read_text()):
            assert int(index) == total
            table = tuple(map(int, raw.split(',')))
            assert len(table) == 25
            data.extend((' '.join(map(str, table))+'\n').encode())
            total += 1
    assert total == 21493
    return bytes(data)


def census(engine, path):
    digest = sha256()
    with path.open('rb') as source:
        for block in iter(lambda: source.read(1024**2), b''):
            digest.update(block)
    assert digest.hexdigest() == '7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727'
    print('67.g', digest.hexdigest())
    print('edges tables quadruples three-blanks records keys')
    result = {}
    for e, expected in ((66, (21493, 56589545, 979, 875, 436)),
                        (67, (613285, 1574090642, 121234, 100381, 9605))):
        with path.open('rb') as source:
            kwargs = {'input': tables66()} if e == 66 else {'stdin': source}
            lines = subprocess.check_output([engine, str(e)], **kwargs).splitlines()
        counts = lines.pop().split()
        assert counts[0] == b'counts' and len(lines) == int(counts[-1])
        records = set()
        # Keep all orders among tied groups. Move the private contact
        # counts and the positive labels with the same permutation.
        for line in lines:
            d, *values = map(int, line.split())
            groups, contacts, tags = values[:4], values[4:8], values[8:]
            assert 0 <= d <= 2 and len(tags)+sum(groups) == 18
            for order in permutations(range(4)):
                g = tuple(groups[i] for i in order)
                if g != tuple(sorted(g)):
                    continue
                c = tuple(contacts[i] for i in order)
                masks = tuple(sorted(sum(((m >> i) & 1) << k for k, i in enumerate(order))
                                     for m in tags))
                records.add(((g, masks), d, c))
        row = (*map(int, counts[1:]), len(records))
        print(e, *row, flush=True)
        assert row == expected
        result[e] = records
    return result


def bounds(groups, labels, p, records):
    """Each yielded alternative sends d, t, the minimum H, c and A."""
    z = range(len(labels))
    q = [m.bit_count()-1 for m in labels]
    b = p-21
    assert q == [2]*b+[1]*(10-2*b)
    rows = [{i for i in z if labels[i] >> a & 1} for a in MARKS]
    length = [groups[a]+len(rows[a]) for a in MARKS]
    data = []
    gain = [0]*6
    for a, k in PAIRS:
        n = 38-length[a]-length[k]+len(rows[a] & rows[k])
        assert 22 <= n <= 28
        first = min(length[a], length[k])
        f = (4, 2, 2, 1+(first == 6), 2*(first == 6)-(first == 8), 1, 1)[n-22]
        if n == 25:
            kept = [j for j in MARKS if j not in (a, k)]
            data.append((a, k, project(groups, labels, a, k), kept, f))
        gain[a] += f
        gain[k] += f
    base = [53+gain[a]-8*length[a]+sum(q[i] for i in rows[a])-2*groups[a]
            for a in MARKS]
    for d in range(3):
        # Each blank meets every full private group. Otherwise the missed
        # blanks together with the group give an independent set of size
        # at least g + (#missed) - [d>0], bounded by four.
        lower = [max(0, v-1-(d > 0)) if v < 4 else 3 for v in groups]
        for t in range((3-(d > 0))*b+1):
            for h in range(6-2*t, 25-2*d-t-sum(lower)):
                delta = h+2*t-6
                if 22-4*b-delta < 10:  # No isolate, plus the triple's extra unit.
                    continue
                for c in distributions(lower, 24-2*d-t-h):
                    A = base.copy()
                    minimum = sum(gain)//2-27+2*b+6+delta-d
                    for a, k, projection, kept, f in data:
                        # All vertices hit by the two omitted marks disappear.
                        # The four private groups, their blank contacts and
                        # the edges between blanks therefore remain unchanged.
                        key = projection, d, tuple(c[j] for j in kept)
                        raised = f
                        if raised == 1 and key not in records[66]:
                            raised += 1
                        if raised == 2 and key not in records[67]:
                            raised += 1
                        A[a] += raised-f
                        A[k] += raised-f
                        minimum += raised-f
                    if minimum <= 11:
                        yield (d, t, minimum, *c, *A)


def search(engine, records):
    print('private alternatives one-six two-sixes after §879, row bounds, common allocation')
    for p, expected in ((21, (84927, 245, 324, 230, 171, 230, 78)), (22, (109185, 324, 174, 163, 47, 150, 25))):
        data = bytearray()
        alternatives = 0
        sizes = (3,)*(p-21)+(2,)*(52-2*p)
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) != p:
                continue
            for labels in profiles(groups, sizes):
                old = Counter()
                check(groups, labels, p, old)
                if not old[1]+old[2]:
                    continue
                cases = list(bounds(groups, labels, p, records))
                alternatives += len(cases)
                for row in [(len(cases), *groups, *labels), *cases]:
                    data.extend((' '.join(map(str, row))+'\n').encode())
        counts = subprocess.check_output([engine, str(p)], input=data).split()
        row = alternatives, *map(int, counts)
        print(p, *row, flush=True)
        assert row == expected


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    engine = Path(sys.argv[1]).resolve()
    print('External placement and row bounds, no Lean decisions.')
    search(engine, census(engine, Path(sys.argv[2])))
