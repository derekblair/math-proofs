"""Exclude the 131-edge profile (2,24,42), conditional on §§862 and 936.

A fingerprint is the mask of neighbors in T, the eight lows. Select
independent low sets and adjoin all possible neighbors of one fixed
vertex. Apply both the eight bound and §35. First do this only for the
two sixes, then for every low. Finally each pair of four-vertex private
groups must pass the same bounds in the presence of the blanks.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from five_load import profiles

count = int.bit_count
SIX = range(2)
LOW = range(8)
MARKS = range(6)
PAIRS = tuple(combinations(MARKS, 2))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def union(values, mask):
    result = 0
    for i in bits(mask):
        result |= values[i]
    return result


def inventories():
    # Saturation leaves two triples and six doubles. Use §183 and
    # merge only by permutations of the six equal private groups.
    seen = set()
    moves = [[sum(1 << p[i] for i in bits(m)) for m in range(64)]
             for p in permutations(MARKS)]
    raw = 0
    for labels in profiles([4]*6, [3,3]+[2]*6):
        raw += 1
        if tuple(sorted(labels)) not in seen:
            for f in moves:
                seen.add(tuple(sorted(f[m] for m in labels)))
            yield labels
    assert raw == 1400


def low_graphs(labels):
    # An edge xy on T costs q(x)+q(y). Four to six edges are
    # possible since there are no isolates and the sixes cost extra.
    graph = [0]*8
    later = [[(j,2+(i<2)+(j<2)) for j in range(i+1,8)
              if not labels[i] & labels[j]] for i in LOW]

    def visit(i, start, left):
        if i == 8:
            yield tuple(graph), left
            return
        if sum(not graph[j] for j in range(i,8)) > left:
            return
        if graph[i]:
            yield from visit(i+1, 0, left)
        for k in range(start, len(later[i])):
            j, price = later[i][k]
            if price <= left and not graph[i] & graph[j]:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
                yield from visit(i, k+1, left-price)
                graph[i] ^= 1 << j
                graph[j] ^= 1 << i

    yield from visit(0, 0, 14)


@cache
def independent(graph):
    return tuple(i for i in range(256) if not union(graph,i) & i)


@cache
def charged(graph, excess):
    """Enumerate all eights touching a six and at least one other low.

    Each costs at least its number of contacts at sixes, with equality
    only on two lows. With m the internal degree sum and k the two
    degrees at sixes, the total cost fits E=14-m-k. At m>=10 each six
    has <=4 high neighbors seeing it alone, since otherwise an independent
    four in T minus the six makes nine. At m=8 a matching gives a stronger
    bound: one charged neighbor could not meet every transversal of the
    other three edges, since its fingerprint is independent. More generally
    the targets hit must contain both ends of one of these edges. Thus in
    all possible cases the budget is tight and every charge uses two lows.
    """
    m = sum(map(count, graph))
    assert m in (8,10,12)
    independent_sets = independent(graph)
    for x in SIX:
        assert any(count(i) >= 4 and not i >> x & 1 for i in independent_sets)
    costs = [2 if m == 8 else max(0, 2-count(graph[x])) for x in SIX]
    assert sum(costs) >= excess
    if sum(costs) > excess:
        return ()
    choices = []
    for x in SIX:
        other = [i for i in LOW if i != x and not graph[x] >> i & 1]
        if m == 8:
            choices.append([(i,j) for i,j in combinations(other,2) if graph[i] >> j & 1])
        else:
            choices.append(list(combinations_with_replacement(other, costs[x])))
    good = []
    for a,b in product(*choices):
        if a.count(1) != b.count(0):
            continue
        paid = tuple([1 | 1 << i for i in a] + [2 | 1 << i for i in b if i])
        # Each seven must see a six or be within distance two of
        # one if the two sixes are independent, else its seven
        # neighbors could be joined to both.
        if not graph[0] & 2:
            near = graph[0] | graph[1]
            if near | union(graph,near) | sum(1 << i for i in set(a+b)) | 3 != 255:
                continue
        good.append(paid)
    return tuple(good)


def slots(labels, graph, fingerprints, vertices):
    # Besides the high neighbors indicated, a six can have singleton
    # fingerprints. These always miss I since the center is not in I.
    # Every possible low neighbor is handled by varying I itself.
    for x in vertices:
        high = 7 - int(x < 2) - count(graph[x])
        other_marks = 63 ^ labels[x]
        for i in independent(graph):
            if i >> x & 1:
                continue
            cap = min(8, 3+count(other_marks | union(labels,i)))
            if high+count(i) > cap + sum(bool(f >> x & 1 and f & i) for f in fingerprints):
                return False
    return True


def prices(labels, graph, paid):
    # §937 with no spare, two blanks and 42 incidences. Each paid
    # vertex contributes one unit, eligible on a mark only if neither
    # low neighbor has that mark. Dropping the blank option is safe
    # for this upper bound, as it would not help any private group.
    assert len(paid) == 4 and all(count(f) == 2 and count(f & 3) == 1 for f in paid)
    length = [4+sum(l >> a & 1 for l in labels) for a in MARKS]
    needs = []
    for a in MARKS:
        price = 0
        for j in MARKS:
            if a == j:
                continue
            n = 38-length[a]-length[j]+sum(l >> a & l >> j & 1 for l in labels)
            assert 22 <= n <= 28 and (n != 25 or min(length[a],length[j]) <= 7)
            price += 9 + (4,2,3,3,2,1,1)[n-22]
        deficit = sum(count(l)-1 - sum(count(labels[j])-1 for j in bits(graph[i]))
                      for i,l in enumerate(labels) if l >> a & 1)
        required = price + deficit - 8*length[a] - 8 + 2
        if required > sum(not union(labels,f) >> a & 1 for f in paid):
            return False
        needs.append(max(required,0))
    return sum(needs) <= len(paid)


def first():
    stats = Counter()
    out = []
    for labels in inventories():
        stats['inventories'] += 1
        for graph, excess in low_graphs(labels):
            stats['graphs'] += 1
            for paid in charged(graph,excess):
                stats['paid'] += 1
                if slots(labels,graph,paid,SIX):
                    stats['slots'] += 1
                    assert all(count(v) == 1 for v in graph)
                    if prices(labels,graph,paid):
                        out.append((labels, graph, tuple(sorted(paid))))
    print('inventory orbits, low graphs, paid choices, slots, prices')
    print(stats['inventories'], stats['graphs'], stats['paid'], stats['slots'], len(out), flush=True)
    assert out == [((7,25,3,34,12,36,24,48), (64,8,32,2,128,4,1,16), (6,17,34,129))]
    return out[0]


def incidence(graph, paid):
    # Each six has three singletons. Remaining eights cost no excess,
    # so each sees just two sevens. If i cannot reach a six x within
    # distance two, it must reach every other seven j independent of x,
    # since N(i) could otherwise be joined to x,j.
    assert all(count(v) == 1 for v in graph)
    fixed = (1,1,1,2,2,2) + paid
    options = []
    required = []
    for i,j in combinations(range(2,8),2):
        if graph[i] >> j & 1:
            continue
        pair = 1 << i | 1 << j
        options.append(pair)
        if any(not (graph[x] & pair) and any(1 << x | 1 << y not in paid for y in (i,j))
               for x in SIX):
            required.append(pair)
    assert len(required) == 12
    for rest in combinations_with_replacement(options, 26-len(fixed)-len(required)):
        high = (*fixed, *required, *rest)
        if all(sum(f >> i & 1 for f in high) == 6 for i in range(2,8)):
            yield tuple(sorted(high))


def choices(labels, graph, high, x):
    # Each high vertex is either blank or private on one mark.
    # Equal fingerprints can be put in order of label, consistently
    # for both low endpoints. For every independent I in T add all
    # high neighbors of x missing I and now count actual marks.
    places = tuple(i for i,f in enumerate(high) if f >> x & 1)
    domains = [[0] + [1 << a for a in MARKS if not union(labels,high[i]) >> a & 1]
               for i in places]
    ties = [j for j in range(1,len(places)) if high[places[j]] == high[places[j-1]]]
    needs = []
    for i in independent(graph):
        m = union(labels,i)
        subset = sum(1 << j for j,h in enumerate(places) if not high[h] & i)
        need = count(i)+count(subset)-3
        if need > count(m):
            needs.append((m,subset,need))
    good = []
    for values in product(*domains):
        if values.count(0)>2 or any(values[j]<values[j-1] for j in ties):
            continue
        if all(count(m | union(values,s))>=r for m,s,r in needs):
            good.append(values)
    return places, good


def assignments(labels, graph, high):
    # Join the local lists on their common entries, keeping the rare
    # ones near the front. No edge between eights has yet been fixed.
    order = (2,5,4,7,3,6,0,1)
    tables = []
    used = set()
    for x in order:
        places, good = choices(labels,graph,high,x)
        old = [i for i,p in enumerate(places) if p in used]
        new = [i for i,p in enumerate(places) if p not in used]
        keys = defaultdict(list)
        for values in good:
            keys[tuple(values[i] for i in old)].append(tuple(values[i] for i in new))
        tables.append(([places[i] for i in old], [places[i] for i in new], keys))
        used.update(places)
    assert used == set(range(26))
    values = [0]*26
    room = [4]*64
    room[0] = 2

    def visit(k):
        if k == len(tables):
            yield tuple(values)
            return
        old, new, keys = tables[k]
        key = tuple(values[p] for p in old)
        for entries in keys.get(key,()):
            for p,a in zip(new,entries):
                values[p] = a
                room[a] -= 1
            if all(room[a]>=0 for a in entries):
                yield from visit(k+1)
            for a in entries:
                room[a] += 1

    yield from visit(0)


def costs(labels, graph, high, values):
    # The remaining degrees are spent on edges among eights.
    private = tuple(tuple(sorted(f for f,m in zip(high,values) if m == 1 << a)) for a in MARKS)
    blanks = tuple(f for f,m in zip(high,values) if not m)
    assert len(blanks) == 2 and all(len(p) == 4 for p in private)
    left = [sum(8-count(f) for f in p) for p in private]
    ends = [sum(1 << i for i,m in enumerate(labels) if m >> a & 1) for a in MARKS]
    base = {}
    for a,b in PAIRS:
        # §936 gives 12 at orders 24 and 25, and 11 at order 26.
        known = sum(count(graph[i] & ends[b]) for i in bits(ends[a]))
        known += sum(count(f & ends[b]) for f in private[a])
        known += sum(count(f & ends[a]) for f in private[b])
        overlap = count(ends[a] & ends[b])
        assert overlap <= 2
        base[a,b] = max(3, 12-int(overlap == 2)-known)

    # By §35 each blank has at least one neighbor in every group.
    # First allocate only the total number of these contacts per group.
    for d in (0,1):
        if d and blanks[0] & blanks[1]:
            continue
        extra = 4 - sum(map(count,blanks)) - 2*d
        if extra < 0:
            continue
        for more in combinations_with_replacement(MARKS, extra):
            c = [2+more.count(a) for a in MARKS]
            lower = base.copy()
            for i in range(2,8):
                a,b = bits(labels[i])
                h = sum(f >> i & 1 for f in blanks)
                # §66 applied in both directions.
                lower[a,b] = max(lower[a,b], 8-min(c[a],c[b])-h)
            free = [left[a]-c[a] for a in MARKS]
            for (a,b),w in lower.items():
                free[a] -= w
                free[b] -= w
            if min(free)>=0 and 2*max(free) <= sum(free):
                yield private, blanks, d, c, lower, free


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub-1) & mask
    yield 0


def pair_check(labels,graph):
    low = [(i,union(labels,i)) for i in independent(graph)]

    @cache
    def minimum(a,b,p,q,blanks=(),u=0,v=0,d=0):
        """Minimum number of private edges under necessary conditions.

        p,q list the low fingerprints of the two groups. Shared low
        neighbors prohibit edges. After fixing an independent set of
        lows and blanks, take any compatible subset on the left and
        all compatible vertices on the right. Apply §35 with both
        private marks allowed even if not used, and also the eight cap.
        """
        pool = tuple(sum(1 << k for k,g in enumerate(q) if not g & f) for f in p)
        marks = 1 << a | 1 << b
        available = [(i, sum(1 << j for j,f in enumerate(p) if not f & i),
                      sum(1 << j for j,f in enumerate(q) if not f & i),
                      min(8,3+count(m | marks))-count(i)) for i,m in low]
        # First ignore both blanks. A matrix must cover enough of
        # each right set B using its selected left rows X.
        needs = [set() for _ in range(16)]
        for _,A,B,cap in available:
            for X in subsets(A):
                need = count(X)+count(B)-cap
                if need > 0:
                    needs[X].add((B,need))
        rules = []
        for X, tests in enumerate(needs):
            if tests:
                allowed = {m for m in range(16) if all(count(m & B)>=r for B,r in tests)}
                if union(pool,X) not in allowed:
                    return 100
                rules.append((X,allowed))

        def contacts(group, total):
            for i,j in product(range(1,16), repeat=2):
                if count(i)+count(j)!=total or (d and i & j):
                    continue
                if not union(group,i) & blanks[0] and not union(group,j) & blanks[1]:
                    yield i,j

        def extends(rows, first, second):
            # No triangle with a blank. A joined pair of blanks
            # cannot be selected together in an independent set.
            if any(union(rows,i) & j for i,j in zip(first,second)):
                return False
            for z in range(1, 3 if d else 4):
                omitted = union(blanks,z)
                left, right = union(first,z), union(second,z)
                for i,A,B,cap in available:
                    if i & omitted:
                        continue
                    for X in subsets(A & ~left):
                        if count(z)+count(X)+count(B & ~right & ~union(rows,X)) > cap:
                            return False
            return True

        if blanks:
            options = list(product(contacts(p,u), contacts(q,v)))
        best = 100
        for rows in product(*(subsets(s) for s in pool)):
            cost = sum(map(count,rows))
            if cost >= best or not all(union(rows,X) in A for X,A in rules):
                continue
            if not blanks or any(extends(rows,i,j) for i,j in options):
                best = cost
        return best

    def test(private,blanks,d,c,lower,free):
        for stage in (1,2):
            for a,b in PAIRS:
                args = (blanks,c[a],c[b],d) if stage == 2 else ()
                price = minimum(a,b,private[a],private[b],*args)
                increase = max(0, price-lower[a,b])
                free[a] -= increase
                free[b] -= increase
                lower[a,b] += increase
                if min(free) < 0:
                    return stage
        return 3
    return test


def run():
    for mask in range(16):
        assert set(subsets(mask)) == {s for s in range(16) if not s & ~mask}
    labels, graph, paid = first()
    check = pair_check(labels,graph)
    stats = Counter()
    for high in incidence(graph,paid):
        stats['incidence'] += 1
        if not slots(labels,graph,high,range(2,8)):
            continue
        stats['sevens'] += 1
        for values in assignments(labels,graph,high):
            stats['labels'] += 1
            for case in costs(labels,graph,high,values):
                stats[check(*case)] += 1
    totals = (stats['incidence'], stats['sevens'], stats['labels'],
              sum(stats[i] for i in (1,2,3)), stats[2]+stats[3], stats[3])
    print('incidence lists, seven slots, labels, allocations, private pairs, with blanks')
    print(*totals)
    assert totals == (16,10,6291,115,12,0)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB twins108.py')
    run()
