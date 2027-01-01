"""Intern pair expressions, stage packed records and check signed pins.

Run with python3 -B. Number keys by first completion with a fixed order
for each set. The proof allows a permutation of scratch addresses.
This checks semantics and size accounting, not discovery, prime
screening, or the cost of modular arithmetic.
"""
from collections import Counter
from itertools import permutations
from random import Random

from check_archive import bank, c, search
from check_pair import factor
from check_segments import pack, restore, unpack
from check_stored_jet import hosts, literal


def compile_pairs(graph, p, stats):
    n = len(graph)
    base = (p+2)*n
    table, code = {}, []

    def intern(op, a, b=None):
        key = op, a, b
        if key in table:
            stats["reused"] += 1
            return table[key]
        j = base+1+len(table)
        table[key] = j
        code.append((op, j, a, b))
        return j

    def gather(indices, term):
        t = intern("const", 0)
        for i in reversed(indices):
            t = intern("add", t, term(i))
        return t

    def inject(vertices, rows):
        if not rows:
            return intern("const", 1)
        head, *tail = rows
        a = gather(vertices, head.__getitem__)
        free = intern("mul", a, inject(vertices, tail))

        def collision(i):
            row = {z: intern("mul", head[z], tail[i][z]) for z in vertices}
            return inject(vertices, tail[:i]+[row]+tail[i+1:])

        collisions = gather(range(len(tail)), collision)
        return intern("add", free, intern("mul", collisions, intern("const", -1)))

    eligible = {}
    for x, y in permutations(range(n), 2):
        allowed = tuple(z for z in range(n) if z != x and z != y
                        and z in graph[x] and y in graph[z])
        if len(allowed) >= p:
            eligible[x, y] = allowed
    sets = set(eligible.values())
    mass = sum(1+len(s) for s in sets)
    load = [sum(x in s for s in sets) for x in range(n)]
    pairs = Counter(x for x, _ in eligible)
    assert mass == len(sets)+sum(load) and sum(pairs.values()) == len(eligible)

    def pair(t):
        x, y = t
        h = intern("mul", x, n+y)
        vertices = eligible[t]
        rows = [{z: n*(2+i)+z for z in vertices} for i in range(p)]
        return intern("mul", h, inject(vertices, rows))

    root = gather(list(eligible), pair)
    code.extend([("const", base, 1, None), ("mul", base, base, root)])
    bound = 3+3*len(eligible)+mass*factor(p, 2)
    assert len(eligible) <= len(code) == len(table)+2 <= bound
    assert all(("mul", x, n+y) in table for x, y in eligible)
    if p == 3:
        for r, scale in ((1, 1), (2, 7)):
            quota = r*sum(map(len, graph))+(n+1)*scale
            paid = [pairs[x]+load[x] for x in range(n)]
            excess = sum(max(0, paid[x]-r*len(graph[x])) for x in range(n))
            if all(z <= scale for z in paid):
                assert excess <= n*scale
                stats["local"] += 1
            if excess <= n*scale:
                assert sum(paid) < quota
                stats["excess"] += 1
            if sum(paid) < quota:
                assert bound <= quota*(3+factor(p, 2))
                stats["aggregate"] += 1
    stats.update(programs=1, instructions=len(code), eligible=len(eligible),
                 sets=len(sets), mass=mass, repeated_sets=len(eligible)-len(sets))
    return code, bound


def fee(b, size, length):
    a, w = (size-1).bit_length(), (length+1).bit_length()
    reg, frame = a+b+1, w+2+3*a+2*b+1
    arith = 2*(b+1)+4*(b+1)*b
    stage = (length+1)*(frame+2*w+1)+(w+1)+(b+2)+length*(frame+w+2)+frame
    forward = length*(arith+3*reg+frame+w+1)+1+(length+1)*frame
    reverse = length*(2*arith+6*reg+frame+w+1)+w+1
    return stage+forward+reverse+2*size*reg


def sweep(code, inputs, q, stats, b=None):
    length, base = len(code), len(inputs)
    if b is None:
        b = q.bit_length()
    assert q <= 1 << b
    size = base+length-1
    a, w = (size-1).bit_length(), (length+1).bit_length()
    stop = 3 << (3*a+2*b)
    bank = [0]*(length+1)
    for pos, (op, j, u, v) in enumerate(code):
        if op == "const":
            assert u in (-1, 0, 1)
            bank[pos] = pack(a, b, op, j, j, j, u % q, 0)
        else:
            bank[pos] = pack(a, b, op, j, u, v, 0, 0)
    bank[length] = stop
    file = [v % q for v in inputs]+[0]*(length-1)
    pos = 0
    while bank[pos] != stop:
        op, j, i, k, u, _ = unpack(a, b, bank[pos])
        x, y = file[i], file[k]
        if op == "const":
            file[j] = u
        elif op == "add":
            file[j] = (x+y) % q
        else:
            file[j] = (x*y) % q
        z = (x, y) if op == "mul" else (0, 0)
        bank[pos] = pack(a, b, op, j, i, k, *z)
        pos += 1
        assert pos+1 < 1 << w
    assert pos == length
    adj = [0]*size
    adj[base] = 1
    while pos:
        pos -= 1
        restore(adj, unpack(a, b, bank[pos]), lambda x, y: (x+y) % q, lambda x, y: x*y % q)
    stats.update(sweeps=1, writes=length, frames=length, reads=length+1, pops=length)
    return file[base], [v*adj[i] % q for i, v in enumerate(inputs)]


def reconstruct(code, inputs, radius, pins, stats):
    """One shared mixed radix with a signed shift, including radius zero."""
    t = (2*radius).bit_length()
    primes = bank(max(1, t))[:t]
    b = c(search(t))
    assert len(primes) == t
    modulus, values = 1, [0]*len(inputs)
    for q in reversed(primes):
        _, residues = sweep(code, inputs, q, stats, b)
        inverse = pow(modulus, -1, q)
        for i, v in enumerate(residues):
            values[i] += modulus*((v+radius-values[i])*inverse % q)
        modulus *= q
        assert values == [(v+radius) % modulus for v in pins]
    assert modulus > 2*radius and [v-radius for v in values] == pins
    stats.update(profiles=1, outputs=len(pins), empty=t == 0)


def affine(n, p, length, stats):
    """Compare the joint charge with the expansion at fixed widths.
    Drop the identical unit-divisor screening fee from both sides.
    """
    s, t = (p+2)*n, (2*(2*n)**(p+2)).bit_length()
    b = c(search(t))
    k, a, w = b*t+1, c(s+length), (length+1).bit_length()
    reg, frame, prod = a+b+1, w+2+3*a+2*b+1, 4*(b+1)*b
    arith, bus = 2*(b+1)+prod, k+3*b+1
    common = 8*(b+1)*k+2*b*prod+2*k*(b+1)
    value = 4*(b+1)*k+4*(b+1)+2*prod+2*k*b+k
    point = 4*(b+1)*2+2*reg+prod  # M = 2
    shift = t*(14*b*t+4*b+6)+5*b+6
    delivery = shift+(s+1)*k+2*t*(s+1)*k+s*k+t*bus*max(0, s-1)
    joint = t*(fee(b, s+length, length)+common)+s*(t*point+t*value+k)+delivery
    setup = 3*frame+4*w+b+6
    tick = 5*frame+5*w+5+3*arith+9*reg
    fixed = t*(setup+common)+shift+k+2*t*k
    gate = t*(tick+2*reg)
    site = t*(2*reg+point+value+2*k+bus)+3*k
    assert fixed+length*gate+s*site == joint+(t*bus if s else 0)
    stats.update(affine=1, bus_slack=t*bus if s else 0)


def main():
    rng, stats = Random(92182), Counter()
    crt = Counter()
    for graph in hosts(rng):
        n = len(graph)
        for row in graph:
            row.extend(rng.choices(row, k=len(row)))
        for p in range(4):
            code, limit = compile_pairs(graph, p, stats)
            affine(n, p, limit, stats)
            rows = [[rng.randrange(-2, 3) for _ in graph] for _ in range(p+2)]
            total, pins = literal(graph, rows, stats)
            inputs = sum(rows, [])
            reconstruct(code, inputs, (2*n)**(p+2), pins, crt)
            for q in (2, 3, 17):
                y, v = sweep(code, inputs, q, stats)
                assert y == total % q and v == [x % q for x in pins]
                b = q.bit_length()
                assert fee(b, len(inputs)+len(code)-1, len(code)) <= fee(b, len(inputs)+limit, limit)
    assert all(stats[k] for k in ("negative", "cancelled", "local", "repeated_sets", "reused"))
    print("Interned pair programs:", dict(stats))
    print("Signed reconstruction:", dict(crt))
    for c in (1, 2, 3):
        p, m = 3, 26*c+2
        graph = [list(range(p, p+m)) for _ in range(p)]+[list(range(p)) for _ in range(m)]
        code, _ = compile_pairs(graph, p, Counter())
        quota = 2*sum(map(len, graph))+(p+m+1)*7
        assert c*quota < m*(m-1) <= len(code)
        print("Bipartite (p, m, c, Q, floor, length):", (p, m, c, quota, m*(m-1), len(code)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
