#!/usr/bin/env python3
from random import Random

SWAP = (0, 1, 3, 2)
LEFT = (0, 2, 1, 3)
RIGHT = (0, 3, 1, 2)

def root(i):
    return {tuple(1 if j == i else 0 for j in range(6))}

def fork(a, b):
    out = set()
    for x in a:
        for y in b:
            q = tuple(LEFT[u] ^ RIGHT[v] for u, v in zip(x, y))
            out.add(q)
            out.add(tuple(SWAP[r] for r in q))
    return out

def line(anchor, d, support):
    for bits in range(1 << len(support)):
        if bits.bit_count() % 2 == 0:
            row = list(anchor)
            for i, k in enumerate(support):
                if bits >> i & 1:
                    row[k] ^= d
            yield tuple(row)

def contains(f, direction):
    return any(set(line(anchor, direction, range(6))) <= f for anchor in f)

def main():
    rng = Random(834701)
    for repetition in range(144):
        x = rng.randrange(6)
        old = [i for i in range(6) if i != x]
        a = [0]*6
        sink = 1
        for i in old[:-1]:
            a[i] = rng.randrange(4)
            sink ^= a[i]
        a[old[-1]] = sink
        a = tuple(a)
        f = set(line(a, 2, old))
        f |= {tuple(SWAP[v] for v in z) for z in f}
        g = fork(f, root(x))
        assert contains(g, 1)
        assert contains(fork(g, root(x)), 2)
        choice = [x] + rng.sample(old, rng.randrange(1, 6))
        pending = [root(y) for y in choice + rng.choices(choice,k=rng.randrange(0, 6))]
        while len(pending) > 1:
            i = rng.randrange(len(pending))
            s = pending.pop(i)
            j = rng.randrange(len(pending))
            t = pending.pop(j)
            pending.append(fork(s, t))
        assert contains(fork(f, pending[0]), 2)
        # This time V is the only supplied old complete direction.
        v = set(line(a, 1, old))
        v |= {tuple(SWAP[w] for w in z) for z in v}
        mixed_below_root = fork(pending[0], root(rng.choice(choice)))
        assert contains(fork(v, mixed_below_root), 2)
    print('PASS 144 anchor checks each for mono/monomono/nonmono-H/mixed-child-V promotion')

if __name__ == '__main__':
    main()
