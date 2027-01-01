"""A four-group cut under a short row needs at least 80 edges.

Delete a degree-seven vertex of an independent dominating five-set in
the order-34 residual, together with its neighbors. The remaining four
members dominate the other 22 vertices of a graph of independence cap
seven. Equality in 44 <= 4*7 + 4*4 gives four groups of four vertices
with one contact and six with two. No pair can repeat. Two copies and
the four vertices private to one endpoint, plus the other two members
of the dominating set, would be independent.

In each triple of groups retain its three pair vertices. These fifteen
vertices have independence cap six since we can add the omitted member
of the dominating set. Any two groups have a perfect matching by Hall:
an independent five there could be joined by the corresponding pair
vertex and both unused members. Write x for the edges between the three
groups, y for the contacts from their pair vertices. The pair vertices
are independent, each meeting only the opposite group and necessarily
meeting it (else take it, the other two and the whole group). Removing
their neighbors leaves cap three, hence at most eight vertices, so y>=4.

Inspect every triple through x+2y=26. The gap g=x+2y-24 is nonnegative.
Summing all four gaps counts each pocket edge twice and each contact
with coefficient two. Thus e(H)=76+sum(g)/2+k, where k counts edges
among pair vertices. At e(H)<=79 we can order the gaps on ABC, ABD,
ACD and BCD by naming the omitted marks. The first three gaps are at
most two except for (0,0,3,3). Normalize the matchings AB, AC and AD
to the identity, join the local data along shared relations and check
the graph on all 22 vertices. On the surviving 26-vertex graphs the
seven rows required by the deleted vertex fail the pair test of §161.

The last test treats the special case of exactly 80 edges with all six
pair vertices in an independent seven outside the four marks. There
are no pair-to-pair edges, the gaps sum to eight and some private
vertex misses all six pair vertices. Sort equal gaps by decreasing x.
As before, the four gaps are freely permuted by permuting the marks.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

PAIRS = tuple(combinations(range(4), 2))
TRIPLES = tuple(combinations(range(4), 3))
PERMS = tuple(permutations(range(4)))


def link(graph, i, j):
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def independent_masks(graph):
    """All independent sets of at least four, including nonmaximal sets."""
    def visit(mask, available):
        if mask.bit_count() >= 4:
            yield mask
        while available:
            i = available.bit_length()-1
            available ^= 1 << i
            yield from visit(mask | (1 << i), available & ~graph[i])

    yield from visit(0, (1 << len(graph))-1)


def within_cap(graph, cap):
    def visit(available, left):
        if left < 0:
            return False
        while available.bit_count() > left:
            i = available.bit_length()-1
            available ^= 1 << i
            if not visit(available & ~graph[i], left-1):
                return False
        return True

    return visit((1 << len(graph))-1, cap)


def contacts(graph, limit):
    """A set of size s must hit at least s-3 independent pair vertices.

    Store, for a proposed contact mask on one group, the indices of all
    missed five-sets and four-sets. No six-set can be missed at all.
    """
    by_size = defaultdict(list)
    for mask in independent_masks(graph):
        if mask.bit_count() >= 7:
            return
        by_size[mask.bit_count()].append(mask)

    def options(i):
        for mask in range(1, 16):
            if mask.bit_count() > limit-2:
                continue
            vertices = mask << (4*i)
            if all(vertices & m for m in by_size[6]):
                yield (mask, *(sum(1 << j for j, m in enumerate(by_size[k]) if not vertices & m)
                               for k in (5, 4)))

    for (a, p, u), (b, q, v), (c, r, w) in product(*(options(i) for i in range(3))):
        y = a.bit_count()+b.bit_count()+c.bit_count()
        if 4 <= y <= limit and not (p & q or p & r or q & r or u & v & w):
            yield (a, b, c), y


def add_edges(graph, choices, left):
    if not left:
        yield graph
        return
    for k, (i, j) in enumerate(choices):
        if not graph[i] & graph[j]:
            new = graph.copy()
            link(new, i, j)
            yield from add_edges(new, choices[k+1:], left-1)


def matchings(perm):
    """Normalize AB and AC to identity and choose BC up to conjugacy."""
    graph = [0]*12
    for i in range(4):
        link(graph, i, i+4)
        link(graph, i, i+8)
        link(graph, i+4, 8+perm[i])
    return graph


def relations(graph):
    return tuple(tuple(graph[4*i+k] >> (4*j) & 15 for k in range(4))
                 for i, j in combinations(range(3), 2))


def local_records():
    # A derangement on four letters has cycle type 4 or 2+2. Since
    # x>=12 and y>=4, the entire sublevel x+2y<=26 fits in x<=18.
    counts = Counter()
    for perm in ((1, 2, 3, 0), (1, 0, 3, 2)):
        graph = matchings(perm)
        choices = [(i, j) for i, j in combinations(range(12), 2)
                   if i//4 != j//4 and not graph[i] >> j & 1 and not graph[i] & graph[j]]
        for x in range(12, 19):
            for new in add_edges(graph, choices, x-12):
                counts[x] += 1
                for masks, y in contacts(new, (26-x)//2):
                    assert x+2*y >= 24
                    yield relations(new), masks, x+2*y-24
    assert list(counts.values()) == [2, 48, 504, 3036, 11568, 29004, 48278]
    print('triple graphs by x=12..18', list(counts.values()))


RENAME = [tuple(sum(1 << p[i] for i in range(4) if mask >> i & 1) for mask in range(16))
          for p in PERMS]
INVERSE = [tuple(p.index(i) for i in range(4)) for p in PERMS]


@lru_cache(None)
def joint(row):
    """Rename both sides of a relation by each simultaneous permutation."""
    return tuple(tuple(rename[row[i]] for i in inv) for rename, inv in zip(RENAME, INVERSE))


def local_tables():
    tables = [defaultdict(set) for _ in range(3)]
    counts = Counter()
    for (a, b, c), masks, gap in local_records():
        counts[gap] += 1
        # Keep the two identity matchings. For a later triple the
        # numbering of the first pocket has already been fixed.
        for key, rename in zip(zip(joint(a), joint(b), joint(c)), RENAME):
            tables[gap][key].add(tuple(rename[i] for i in masks))
    sizes = [len(t) for t in tables]
    assert sizes == [222, 6552, 54462] and counts[0] == 100
    print('records by gap', sorted(counts.items()), 'distinct pocket graphs after renaming', sizes)
    return tables


def anchors(table):
    # Use one ABC graph per orbit. All permutations of contact masks
    # that preserve its three relations remain available in the table.
    used = set()
    for ab, ac, bc in sorted(table):
        if (ab, ac, bc) not in used:
            used.update(zip(joint(ab), joint(ac), joint(bc)))
            yield ab, ac, bc


@lru_cache(None)
def transpose(row):
    return tuple(sum(1 << i for i, mask in enumerate(row) if mask >> j & 1) for j in range(4))


@lru_cache(10000)
def fourth_edges(bits):
    """Enumerate every allowed CD relation containing a perfect matching."""
    masks = set()
    for p in PERMS:
        matching = sum(1 << (4*i+j) for i, j in enumerate(p))
        if not matching & ~bits:
            extra = bits ^ matching
            subset = extra
            while True:
                masks.add(subset | matching)
                if not subset:
                    break
                subset = (subset-1) & extra
    return [tuple(mask >> (4*i) & 15 for i in range(4)) for mask in sorted(masks)]


def pockets(n, edges):
    graph = [0]*(4*n)
    for (i, j), row in zip(combinations(range(n), 2), edges, strict=True):
        for k, mask in enumerate(row):
            graph[4*i+k] |= mask << (4*j)
        for k, mask in enumerate(transpose(row)):
            graph[4*j+k] |= mask << (4*i)
    return graph


@lru_cache(20000)
def remaining(edges, budget):
    graph = pockets(3, edges)
    x = sum(map(int.bit_count, graph))//2
    return [(masks, x+2*y-24) for masks, y in contacts(graph, (24+budget-x)//2)]


@lru_cache(None)
def normalize(row):
    """Number the second side by its partners in a perfect matching."""
    k = next(i for i, p in enumerate(PERMS) if all(mask >> j & 1 for mask, j in zip(row, p)))
    rename = RENAME[PERMS.index(INVERSE[k])]
    return tuple(rename[m] for m in row), k


@lru_cache(100000)
def renumber(row, h, j):
    rename = RENAME[PERMS.index(INVERSE[j])]
    return tuple(rename[row[i]] for i in PERMS[h])


def lookup(tables):
    @lru_cache(60000)
    def fixed(bc, bd, cd, gap):
        # Number C and D afresh relative to B, then return the three
        # contact masks in the original numbering.
        a, h = normalize(bc)
        b, j = normalize(bd)
        edges = (a, b, renumber(cd, h, j))
        if gap <= 2:
            masks = tables[gap].get(edges, ())
        else:
            masks = [m for m, g in remaining(edges, gap) if g == gap]
        return [(x, RENAME[h][y], RENAME[j][z]) for x, y, z in masks]
    return fixed


def outside(graph, groups):
    result = graph+[0]*6
    for triple, masks in zip(TRIPLES, groups, strict=True):
        for i, mask in zip(triple, masks, strict=True):
            j = 16+PAIRS.index(tuple(v for v in triple if v != i))
            result[j] |= mask << (4*i)
            for k in range(4):
                if mask >> k & 1:
                    result[4*i+k] |= 1 << j
    return result


def triangle_free(graph):
    return all(not (graph[i] >> j & 1 and graph[i] & graph[j])
               for i, j in combinations(range(len(graph)), 2))


def restore(graph):
    result = graph+[0]*4
    for i in range(4):
        for v in range(4):
            link(result, 22+i, 4*i+v)
        for k, pair in enumerate(PAIRS):
            if i in pair:
                link(result, 22+i, 16+k)
    return result


def maximal_rows(graph):
    def visit(mask, pool):
        if not pool and all(mask >> i & 1 or row & mask for i, row in enumerate(graph)):
            yield mask
        while pool:
            i = pool.bit_length()-1
            pool ^= 1 << i
            yield from visit(mask | (1 << i), pool & ~graph[i])

    yield from visit(0, (1 << len(graph))-1)


def seven_rows(graph):
    sevens = [m for m in independent_masks(graph) if m.bit_count() == 7]
    signatures = sorted((sum(1 << i for i, m in enumerate(sevens) if not m & row)
                         for row in maximal_rows(graph)), key=int.bit_count)
    # A zero signature could be used repeatedly. Otherwise every choice
    # conflicts with itself, so we can search in increasing index order.
    if 0 in signatures:
        return True

    def visit(pool, left):
        if not left:
            return True
        for i, sig in enumerate(pool):
            if len(pool)-i < left:
                break
            if visit([s for s in pool[i+1:] if not sig & s], left-1):
                return True
        return False

    return visit(signatures, 7)


def test_edges(graph, budget, counts, limit):
    # An edge between two pair vertices requires disjoint traces.
    choices = [(16+i, 16+j) for i, j in combinations(range(6), 2)
               if set(PAIRS[i]).isdisjoint(PAIRS[j])]
    assert sum(map(int.bit_count, graph))//2 == limit-28-budget
    for n in range(budget+1):
        for new in add_edges(graph, choices, n):
            if max(map(int.bit_count, new[16:])) > 5 or not within_cap(new, 7):
                continue
            restored = restore(new)
            assert triangle_free(restored) and within_cap(restored, 7)
            assert max(map(int.bit_count, restored)) <= 7
            counts['cuts'] += 1
            counts['edges'+str(limit-budget+n)] += 1
            assert not seven_rows(restored)


@lru_cache(60000)
def compatible(row, left, right):
    """The contacts of one pair vertex must be independent."""
    return all(not right & m for i, m in enumerate(row) if left >> i & 1)


def combine(edges, options, slack, counts, limit):
    ab, ac, ad, bc, bd, cd = edges
    # The three masks on ABC describe A to BC, B to AC, C to AB.
    # First check the pair vertices AB and CD, then the remaining four.
    first, second, third, fourth = options
    left = [(p, q) for p, q in product(first, second) if compatible(cd, p[2], q[2])]
    right = [(r, s, g) for r, (s, g) in product(third, fourth) if compatible(ab, r[0], s[0])]
    if not left or not right:
        return
    counts['matched'] += 1
    graph = None
    for (p, q), (r, s, gap) in product(left, right):
        if not (compatible(ad, p[0], s[2]) and compatible(bd, p[1], r[2])
                and compatible(ac, q[0], s[1]) and compatible(bc, q[1], r[1])):
            continue
        counts['triangle_free'] += 1
        if limit == 80:
            # For each pocket take the union of its three contact
            # masks. A missed private vertex is the seventh vertex.
            if min(p[0] | q[0] | r[0], p[1] | q[1] | s[0],
                   p[2] | r[1] | s[1], q[2] | r[2] | s[2]) == 15:
                continue
            counts['missed'] += 1
        if graph is None:
            graph = pockets(4, edges)
        new = outside(graph, (p, q, r, s))
        if max(map(int.bit_count, new[:16])) > 6 or max(map(int.bit_count, new[16:])) > 5:
            continue
        counts['degrees'] += 1
        assert triangle_free(new) and (slack-gap) % 2 == 0
        assert limit == 79 or gap == slack
        test_edges(new, (slack-gap)//2, counts, limit)


@lru_cache(50000)
def allowed(bc, bd):
    """A CD edge cannot close a triangle with any vertex of B."""
    cb, db = transpose(bc), transpose(bd)
    return sum(1 << (4*i+j) for i, a in enumerate(cb) for j, b in enumerate(db) if not a & b)


@lru_cache(None)
def size(row):
    return sum(map(int.bit_count, row))


def join(tables, fixed, gaps, counts, limit, *, visit=combine):
    i, j, k = gaps
    slack = 2*(limit-76)-sum(gaps)
    first, second = tables[i], tables[j]
    extensions, candidates = defaultdict(list), defaultdict(list)
    for ab, ad, bd in second:
        extensions[ab].append((ad, bd, size(ab)+size(ad)+size(bd)))
    if k <= 2:
        for ac, ad, cd in tables[k]:
            candidates[ac, ad].append(cd)
    for ab, ac, bc in anchors(first):
        p = first[ab, ac, bc]
        x1 = size(ab)+size(ac)+size(bc)
        for ad, bd, x2 in extensions[ab]:
            if k <= 2 and (ac, ad) not in candidates:
                continue
            bits = allowed(bc, bd)
            if bits.bit_count() < 4:
                continue
            # For the special check the last gap is exactly slack. On
            # ties we may sort x in reverse order, including the last
            # two triples whose shared CD contribution cancels here.
            left = size(ac)+size(ad)
            if limit == 80 and ((i == j and x1 < x2) or
                                (k == slack and left < size(bc)+size(bd))):
                continue
            q = second[ab, ad, bd]
            choices = candidates[ac, ad] if k <= 2 else fourth_edges(allowed(ac, ad) & bits)
            for cd in choices:
                if (cd[0] | cd[1] << 4 | cd[2] << 8 | cd[3] << 12) & ~bits:
                    continue
                x3 = left+size(cd)
                if limit == 80 and j == k and x2 < x3:
                    continue
                if (x3+k) % 2 or x3 > 16+k:
                    continue
                if not any(compatible(cd, a[2], b[2]) for a, b in product(p, q)):
                    continue
                r = tables[k][ac, ad, cd] if k <= 2 else fixed(ac, ad, cd, k)
                if not r:
                    continue
                if limit == 80:
                    s = [(m, slack) for m in fixed(bc, bd, cd, slack)]
                else:
                    s = [(m, g) for m, g in remaining((bc, bd, cd), slack) if k <= g <= slack]
                if not s:
                    continue
                counts['joins'] += 1
                visit((ab, ac, ad, bc, bd, cd), (p, q, r, s), slack, counts, limit)


def main():
    tables = local_tables()
    fixed = lookup(tables)
    for limit in (79, 80):
        counts = Counter()
        cases = [g for g in combinations_with_replacement(range(5), 3)
                 if sum(g)+g[2] <= 2*(limit-76)]
        assert len(cases) == (9 if limit == 79 else 15)
        for gaps in cases:
            join(tables, fixed, gaps, counts, limit)
        print('through 79' if limit == 79 else 'special 80', len(cases), 'gap cases', dict(counts))
        assert counts['cuts'] == counts['edges79'] == (18 if limit == 79 else 0)
        print('seven-row survivors', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    main()
