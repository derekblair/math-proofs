"""Bounded checks for row IDs, active tuples and deferred tests.

Use python3 -B. Emit every branch, including impossible reports. Compare
with the set-based compiler for instruction counts and with literal
injections for signed output. Charges are checks of the logical schedules.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

from check_archive import c
from check_emit import build
from check_levels import addresses, directory_price, pack_price, paint_fee
from check_moment_width import screen
from check_shores import literal, paths, rank, sweep
from check_trace import bound, degree
from check_twins import intern, transpose
from check_walk_tail import prices

bits = int.bit_length


def vectors(active, letters, default, k, stats):
    """Starting at the last coordinate, extend each suffix by all letters."""
    rows, updates = [(default,)*k], 0
    for i in reversed(active):
        rows = [r[:i]+(a,)+r[i+1:] for r in rows for a in letters]
        updates += len(rows)
    assert updates <= len(active)*len(rows)
    assert len(rows) == len(set(rows)) == len(letters)**len(active)
    assert all(all(x in letters if i in active else x == default
                   for i, x in enumerate(row)) for row in rows)
    stats.update(updates=updates, vectors=len(rows))
    return rows


def plan(raw, order, stats):
    n, d, e = len(raw), c(len(raw)), sum(map(len, raw))
    books, seen, directory = [], 0, 0
    limit, _, _, rate = directory_price(n, e, bits(n))
    for j in range(d):
        codes = addresses(order, j+1)
        retained = [[y for y in row if codes[x][:-1] == codes[y][:-1]
                     and codes[x][-1] != codes[y][-1]] for x, row in enumerate(raw)]
        work = Counter()
        rows = transpose(transpose(retained, work), work)
        labels = [a if retained[x] else None for x, a in enumerate(intern(rows, work))]
        panel = {x: frozenset(row) for x, row in enumerate(retained)}
        panel[None] = frozenset()
        assert all(panel[x] == panel[labels[x]] for x in order)
        assert len({None, *labels}) == len(set(panel.values()))
        books.append((labels, panel))
        kept = sum(map(len, retained))
        seen += kept
        directory += paint_fee(n, j)*(2*bits(n)+1)+(n+e)*rate+pack_price(n, kept, bits(n))
    assert seen == e and directory <= limit

    marked = dict.fromkeys([None, *order], False)
    q = r = v = 0

    def visit(vs, j):
        nonlocal q, r, v
        if j == d:
            assert len(vs) <= 1
            return vs, len(vs)+1
        s, t = vs[:len(vs)//2], vs[len(vs)//2:]
        l, lc = visit(s, j+1)
        u, uc = visit(t, j+1)
        labels, panel = books[j]
        assert not any(marked.values())
        marked[None], items = True, [None]
        for x in reversed(vs):
            a = labels[x]
            if not marked[a]:
                marked[a] = True
                items.insert(0, a)
        assert len(items) == len(set(items)) <= len(vs)+1
        assert set(items) == {a for a in marked if marked[a]}
        for a in reversed(items):
            marked[a] = False
        assert not any(marked.values())
        colors = {frozenset()}
        for here, there in ((s, t), (t, s)):
            rows = [frozenset(raw[x]).intersection(there) for x in here]
            assert rows == [panel[labels[x]] for x in here]
            colors.update(rows)
            q, r = max(q, len(set(rows))), max(r, rank(rows, there))
            for b in range(v+1, len(there)+1):
                if any(len({row.intersection(z) for row in rows}) == 2**b
                       for z in combinations(there, b)):
                    v = b
        assert {panel[a] for a in items} == colors and len(items) == len(colors)
        fee = lc+uc+3*len(vs)+4*len(items)+1
        assert fee <= (7*(d-j)+1)*len(vs)+10*2**(d-j)-5
        stats.update(resets=1, marks=len(items), repeated=len(vs)+1-len(items))
        return (books[j], items, l, u), fee

    root, visits = visit(order, 0)
    assert q <= bound(r, v) <= 2**r
    stats.update(visits=visits, levels=d, strict_vc=bound(r, v) < 2**r)
    return root, visits, directory, (q, bound(r, v), 2**r)


def event_count(node, a, depth=0):
    """Independent recurrence on role counts, with no test of a weight or ID."""
    if len(node) <= 1:
        return depth+1
    if not a:
        return 1
    _, palette, left, right = node
    total = 1
    for b in range(a+1):
        fan = len(palette)**a if 0 < b < a else 1
        total += comb(a, b)*(2+fan*(2+event_count(left, b, depth+1)
                                   + event_count(right, a-b, depth+1)))
    return total


def draw(root, n, k, stats):
    code, edges = [], paths(k-2)
    events = columns = leaves = 0

    def emit(op, x, y=None):
        code.append((op, x, y))
        return n*k+len(code)-1, 1

    def pair(op, a, b):
        nonlocal columns
        columns += bits(max(a[1], b[1]))
        return emit(op, a[0], b[0])[0], a[1]+b[1]+1

    def accepts(i, x, stack):
        for (labels, panel), partners, u in stack:
            if (labels[x] if partners else None) != u[i]:
                return False
            if any(x not in panel[u[j]] for j in partners if (j, i) in edges):
                return False
        return True

    def visit(node, active, stack):
        nonlocal events, leaves
        events += 1
        if len(node) <= 1:
            events += len(stack)
            stats['frames'] += len(stack)
            if len(active) != 1:
                return emit('lit', int(not active))
            i, = active
            outer, inner = emit('lit', 0), emit('lit', 0)
            for x in node:
                if accepts(i, x, stack):
                    leaves += 1
                    gate = emit('mul', emit('lit', 1)[0], i*n+x)[0]
                    inner = pair('add', inner, (gate, 2))
            return pair('add', outer, inner)
        if not active:
            return emit('lit', 1)
        book, items, left, right = node
        outer = emit('lit', 0)
        for select in vectors(active, (False, True), False, k, stats):
            b = tuple(i for i in active if select[i])
            c = tuple(i for i in active if not select[i])
            letters = items if b and c else [None]
            events += 2  # Selection and inner loop opening.
            inner = emit('lit', 0)
            for u in vectors(active, letters, None, k, stats):
                events += 2  # Report and product.
                stats['reports'] += 1
                x = visit(left, b, stack+[(book, c, u)])
                y = visit(right, c, stack+[(book, b, u)])
                inner = pair('add', inner, pair('mul', x, y))
            outer = pair('add', outer, inner)
        return outer

    last, size = visit(root, tuple(range(k)), [])
    assert last == n*k+size-1 and size == len(code)
    assert events == event_count(root, k) <= size*(bits(n)+1)
    peaks = []
    for op, x, y in code:
        if op == 'lit' or y < n*k:
            peaks.append(0)
        else:
            peaks.append(max(peaks[x-n*k], 1+peaks[y-n*k]))
    assert peaks[-1] == (3*c(n)+2 if n >= 2 else 0)
    stats.update(events=events, instructions=size, exact_peaks=1)
    return code, size-leaves, columns, events


def charge(n, e, k, widths, visits, directory, length, cells, columns, events, stats):
    h, u = bits(n), bits(3)
    unit = 2*h+3
    event = (k+1)*(8*unit+2*(h+1)+k+2)
    limit = (7*h+1)*n+20*(n+1)
    assert visits <= limit
    extra = (n+1+3*n*c(n)+visits)*unit+events*event
    b, t, screen_cost = screen(n, 3, k-2, Counter())[4:7]
    port, count = bits(k)+h, k*n

    def writer(size, d):
        a, index = port+d+1, d+1
        wire, _, run, point, shared, each, _ = prices(b, t, a, index, u, count)
        frame = index+2+3*a+2*b+1
        prep = 2*(count+size+1)*wire+b+2+size*run+wire+index+2+2*frame
        copy = 2*(port+t+2)+3*port+1
        return ((size+1)*(frame+2*index+1)+index+1+(n+1)*screen_cost+t*prep
                + shared+count*(t*point+each+copy)+port+1)

    def traffic(d, trials):
        return (3+trials)*(d+3+port+3*d+1)

    syntax = columns+cells*traffic(bits(length), bits(2*(n*3)**k))
    current = directory+extra+syntax+writer(length, bits(length))
    for q in widths:
        g = 2*((1+6*2**k)*(h+1))**k*(2*q+1)**degree(k)
        L, D = (n+1)*g, h+1+bits(g)
        key_cap = (n+1+3*n*h+limit)*unit+L*(h+1)*event
        emit_cap = L*(D+traffic(D, t))
        assert length <= L and bits(length) <= D
        assert extra <= key_cap and syntax <= emit_cap
        assert current <= directory_price(n, e, h)[0]+key_cap+emit_cap+writer(L, D)
        stats['prices'] += 1


def check(raw, order, p, seed, stats):
    n, k = len(raw), p+2
    root, visits, directory, widths = plan(raw, order, stats)
    # Materialize the set-based program separately, freeing it before the ID run.
    ref, records, _, r = build(tuple(map(frozenset, raw)), order, k)
    length = len(ref)
    del ref
    code, cells, columns, events = draw(root, n, k, stats)
    assert len(code) == length and records == cells and widths[-1] == 2**r
    weights = [[(1, -2, 0, 3, -1)[(x+2*i+seed) % 5] for x in range(n)] for i in range(k)]
    expected = literal(raw, order, paths(p), [set(order)]*k, weights)
    total, entries = sweep(code, weights)
    assert (total, entries) == expected
    assert all(sum(entries[i*n:(i+1)*n]) == total for i in range(k))
    charge(n, sum(map(len, raw)), k, widths, visits, directory, length,
           cells, columns, events, stats)
    stats.update(programs=1, entries=len(entries), sums=k, nonzero=sum(x != 0 for x in entries))
    return total


def tests():
    stats = Counter()
    for n in range(4):
        arcs = tuple(permutations(range(n), 2))
        order = tuple(reversed(range(n)))
        for mask in range(1 << len(arcs)):
            rows = [[] for _ in order]
            for bit, (x, y) in enumerate(arcs):
                if mask >> bit & 1:
                    rows[x].extend([y]*(1+bit % 3))
            for p in (0, 1):
                check(rows, order, p, mask, stats)
    # Two distinct middle images and out-of-order duplicates.
    raw = [[3, 2, 3], [], [1], [1, 1]]
    assert check(raw, (1, 0, 3, 2), 2, 1, stats) == -6
    # Rank three and VC dimension one at the root, with a reverse arc.
    check([[3], [4, 4], [5], [1], [], []], tuple(range(6)), 1, 3, stats)
    for n in (4, 5, 6, 7, 8):
        order = tuple(range(n))
        check([[y for y in order if x//2 != y//2] for x in order], order, 0, n, stats)
    assert stats['strict_vc'] and stats['repeated'] and stats['updates'] > stats['vectors']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('deferred row IDs', dict(tests()))
