"""Bounded tests of fused sizing and scratch reuse. Run with python3 -B.

Generate the full nested sums and all products, with no feasibility pruning.
Replay in a destructive register file, reverse through the saved operands,
and compare against direct signed injections. This does not run Lean.
"""
from collections import Counter
from itertools import permutations, product

from check_archive import c, search
from check_shores import literal, paths, rank
from check_walk_tail import prices

bits = int.bit_length


def combine(x, y):
    """One ripple addition on the longer child width. Keep the carry."""
    d = max(bits(x), bits(y))
    z, carry = 0, 1
    for i in range(d):
        carry, digit = divmod(((x >> i) & 1) + ((y >> i) & 1) + carry, 2)
        z |= digit << i
    z |= carry << d
    assert z == x+y+1
    return z, d


def build(rows, order, k):
    code, ranks = [], [0]
    n, edges = len(order), paths(k-2)

    def lit(slot, value):
        code.append(('lit', slot, value))
        return 1, 1, 0

    def leaf(slot, i):
        code.extend((('lit', slot, 1), ('input', slot, i)))
        return 2, 1, 0

    def pair(op, slot, a, b):
        code.append((op, slot, slot+1))
        size, columns = combine(a[0], b[0])
        return size, a[1]+b[1]+1, a[2]+b[2]+columns

    def visit(d, vs, domains, slot):
        active = tuple(domains)
        if not active:
            return lit(slot, 1)
        if not d:
            if len(active) != 1:
                return lit(slot, 0)
            i, = active
            outer, inner = lit(slot, 0), lit(slot+1, 0)
            for x in vs:
                if x in domains[i]:
                    inner = pair('add', slot+1, inner, leaf(slot+2, i*n+x))
            return pair('add', slot, outer, inner)

        s, t = vs[:len(vs)//2], vs[len(vs)//2:]
        empty = frozenset()
        colors = {empty}
        for here, there in ((s, t), (t, s)):
            ranks.append(rank([rows[x] for x in here], there))
            colors.update(rows[x].intersection(there) for x in here)
        outer = lit(slot, 0)
        for split in product((0, 1), repeat=len(active)):
            left, right = ([i for i, side in zip(active, split, strict=True) if side == b]
                           for b in (0, 1))
            palette = colors if left and right else {empty}
            inner = lit(slot+1, 0)
            for slate in product(palette, repeat=len(active)):
                labels = dict(zip(active, slate, strict=True))

                def child(own, other, here, there):
                    return {i: {x for x in here if x in domains[i]
                                and (rows[x].intersection(there) if other else empty) == labels[i]
                                and all(x in labels[j] for j in other if (j, i) in edges)}
                            for i in own}

                a = visit(d-1, s, child(left, right, s, t), slot+2)
                b = visit(d-1, t, child(right, left, t, s), slot+3)
                inner = pair('add', slot+1, inner, pair('mul', slot+2, a, b))
            outer = pair('add', slot, outer, inner)
        return outer

    length, cells, columns = (visit(c(n), order, dict.fromkeys(range(k), set(order)), 0)
                              if n else lit(0, 0))
    assert length == len(code) and cells == length-sum(op == 'input' for op, _, _ in code)
    assert columns <= length*bits(length)
    return code, cells, columns, max(ranks)


def replay(code, K, weights, modulus):
    inputs = [a for row in weights for a in row]
    offset = len(inputs)
    values = [a % modulus for a in inputs] + [0]*(K+1)
    stack = list(code) + ['stop']
    for j, insn in enumerate(stack):
        if insn == 'stop':
            assert j == len(code)
            break
        op, slot, operand = insn
        i = offset+slot
        if op == 'lit':
            values[i] = operand
            stack[j] = (op, i, None, None, None)
        else:
            y = operand if op == 'input' else offset+operand
            a, b = values[i], values[y]
            stack[j] = (op, i, y, a, b)
            values[i] = (a+b if op == 'add' else a*b) % modulus
    adj = [0]*len(values)
    adj[offset] = 1
    for j in reversed(range(len(code))):
        op, i, y, a, b = stack[j]
        diff, adj[i] = adj[i], 0
        if op != 'lit':
            adj[i] = (diff if op == 'add' else diff*b) % modulus
            adj[y] = (adj[y]+(diff if op == 'add' else diff*a)) % modulus
    return values[offset], [w*adj[i] % modulus for i, w in enumerate(inputs)]


def account(n, p, M, length, cells, columns, r, stats):
    h, u, k = bits(n), bits(M), 2+p
    s, K = n*k, min(3*c(n)+2, length)
    t = bits(2*(n*M)**k)
    b = c(search(t))
    cursor = bits(length+1)

    def bank(cap):
        a = c(s+cap+1)
        payload = 2+3*a+2*b
        space = 2*(s+cap+1)*b+(length+1)*payload+cursor
        wire, _, run, unit, _, _, _ = prices(b, t, a, cursor, u, s)
        frame = payload+cursor+1
        opening = (length+1)*(frame+2*cursor+1)+cursor+1
        sweep = 2*(s+cap+1)*wire+b+2+length*run+wire+cursor+2+2*frame
        return a, space, opening+t*(sweep+s*unit)

    a, space, work = bank(K)
    A, old, before = bank(length)
    assert work <= before and space+2*(length-K)*b+3*(length+1)*(A-a) == old
    q = 2**r
    g = 2*((11+2**k*(4*(q+q+1)**k+2))*(h+1))**k
    d, D = bits(length), h+1+bits(g)
    T = 2+(h+u)*k
    assert length <= (n+1)*g and d <= D and t <= T
    record = 3+bits(k)+h+3*d
    fee = columns+cells*(3+t)*(d+record+1)
    rate = D+(3+T)*(D+3+bits(k)+h+3*D+1)
    assert fee <= (n+1)*g*rate
    stats.update(layouts=1, shorter=K < length, narrower=a < A, fewer_steps=work < before)


def check(rows, order, p, seed, stats):
    n, k = len(order), 2+p
    code, cells, columns, r = build(tuple(map(frozenset, rows)), order, k)
    length = len(code)
    K = min(3*c(n)+2, length)
    peak = max(i for _, i, _ in code)
    assert peak == (3*c(n)+2 if n >= 2 else 0)
    assert peak <= K
    weights = [[(1, -2, 3, 0, 1)[(x+2*i+seed) % 5] for x in range(n)] for i in range(k)]
    result, entries = literal(rows, order, paths(p), [set(order)]*k, weights)
    for q in (2, 7):
        assert replay(code, K, weights, q) == (result % q, [a % q for a in entries])
        stats.update(residue_sums=1, residue_entries=len(entries))
    for M in (3, 2**32+1):
        account(n, p, M, length, cells, columns, r, stats)
    stats.update(programs=1, instructions=length, records=cells, columns=columns, tight=peak == K)


def tests():
    stats = Counter()
    for n in range(4):
        arcs = list(permutations(range(n), 2))
        order = tuple(reversed(range(n)))
        for seed in range(1 << len(arcs)):
            rows = [[] for _ in order]
            for i, (x, y) in enumerate(arcs):
                if seed >> i & 1:
                    rows[x].extend([y]*(1+i % 3))
            for p in (0, 1):
                check(rows, order, p, seed, stats)
    check([[1, 2, 3], [2, 3], [3], []], (0, 2, 3, 1), 2, 0, stats)
    for n in (5, 8, 9, 16, 17, 32, 33):
        check([[] for _ in range(n)], tuple(range(n)), 0, n, stats)
    edge_lengths = (0, 1, 2, 3, 4, 7, 8, 15, 16, 2**32-1, 2**32, 2**67+1)
    for x, y in product(edge_lengths, repeat=2):
        combine(x, y)
        stats['carry_checks'] += 1
    assert stats['tight'] and stats['narrower'] and stats['shorter'] == stats['fewer_steps']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('measured formula and capped registers', dict(tests()))
