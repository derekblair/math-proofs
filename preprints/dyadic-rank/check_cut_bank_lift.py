"""Run python3 -B with assertions. Check the doubled port map in both directions.

Read every primal and adjoint, including entries the caller discards. The
oracles expand two-edge paths on the original and enlarged supports. No
oracle data enters the packed compiler or its collision controller.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial, prod
from random import Random

from check_cut_bank_acquire import encode
from check_cut_bank_choices import Workspace
from check_cut_bank_family import Watched
from check_cut_bank_fast import Doubled, caller, invoke
from check_cut_bit_compiler import Heap
from check_cut_padding import direct, padded
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_cut_uniform_pivot import Graph
from check_tiled import coefficients


def groups(digits):
    """Decode the collision path without the machine's postfix links."""
    pending = [(j+2,) for j in range(len(digits))]
    done = []
    for d in digits:
        first = pending.pop(0)
        if d == len(pending):
            done.append(first)
        else:
            pending[d] = first + pending[d]
    return done


class Lift(Watched):
    def play(self, stats):
        raw, extended, anchor, rows, paths = self.case
        m, q, n, p = self.m, self.q, len(raw), len(rows)-2
        blocks = groups(next(paths))
        roles = [(0,), (1,)] + blocks
        values = [[prod(rows[i][x] for i in block) for x in range(n)] + [0]*n
                  for block in roles]
        values += [[int(x == anchor) for x in range(2*n)] for _ in range(p-len(blocks))]
        total, adjoints = direct(extended, values, [(j+2,) for j in range(p)])
        original, pullback = direct(raw, rows, blocks)
        assert original == total
        self.reply = [original] + pullback
        flat = sum(values, [])
        for i, w in enumerate(flat):
            addr = self.ports+2*i
            assert m.peek(addr) == w % q and m.peek(addr+1) == 0
        value = super().play(stats)
        assert value == total % q
        for i, g in enumerate(adjoints):
            role, x = divmod(i, 2*n)
            addr = self.ports+2*i
            assert m.peek(addr+1) == g % q
            if role >= len(roles) or x >= n:
                stats['discarded'] += 1
                if g % q:
                    stats['discarded_live'] += 1
                    stats['discarded_live_zero'] += flat[i] % q == 0
        stats.update(port_pairs=len(flat), replies=1, nonzero=value != 0)
        return value

    def observe(self, answer):
        assert all(self.m.peek(answer+i) == v % self.q for i, v in enumerate(self.reply))


def file(raw, order, rows, rng, stats):
    n, p, m = len(raw), len(rows)-2, Heap()
    arcs = [(x, y) for x, row in enumerate(raw) for y in row]
    # Repeat arcs in the file only. Both oracles use the simple support.
    pairs = arcs + arcs[::2]
    rng.shuffle(pairs)
    for i, x in enumerate(order):
        pairs.insert(2*i, (n, x))
    g = Graph(m, n, p, 2, encode(n, 2, sum(rows, []), pairs))
    double = Doubled(g)
    ext, anchor = padded(raw, order, p, Counter())
    seq = order+[n+x for x in order]
    assert double.anchor == anchor
    for i, x in enumerate(seq):
        assert m.peek(double.order+i) == x
        assert list(double.row(i)) == [j for j, y in enumerate(seq) if y in ext[x]]
    stats.update(files=1, repeats=len(pairs)-n-len(arcs))
    return g, double, ext, anchor


def small(raw, tensor, rng, stats):
    """One path of every survivor count on each nonempty vertex set."""
    n, p, q = len(raw), 6, 5
    order = rng.sample(range(n), n)
    rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)]
    g, double, ext, anchor = file(raw, order, rows, rng, stats)
    st, m = Counter(), g.m
    body = Lift(double, p, q, tensor, st)
    body.inspect(2*n*(p+2), st)
    weights = m.reserve(2*n*(p+2))
    for i in range(n*(p+2)):
        m[weights+2*i] = g.weight(i) % q
    answer = m.reserve(1+n*(p+2))
    space = Workspace(p, rng)
    for k in rng.sample(range(1, p+1), p):
        merge = rng.sample(range(p-1), p-k)
        digits = [rng.randrange(d) if j in merge else d for j, d in enumerate(reversed(range(p)))]
        for i, digit in enumerate(digits):
            space.digit(i, digit)
        assert space.replay() == k == len(groups(digits))
        body.case = raw, ext, anchor, rows, iter([digits])
        invoke(body, p, n, anchor, weights, answer, space, k, st)
        body.observe(answer)
    assert st['replies'] == p
    stats.update(st)


def dropped(tensor, rng, stats):
    """A directed example with J-I on one sibling cut and a sparse reverse."""
    n, p = 8, 4
    order = [6, 4, 1, 2, 0, 7, 3, 5]
    raw = [[] for _ in range(n)]
    for i, x in enumerate(order):
        raw[x] = [y for j, y in enumerate(order) if
                  (i % 4 != j % 4 if i < 4 or j >= 4 else j == 0)]
    rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)]
    total, grad, pins = reference(raw, rows, stats)
    assert total == -42 and any(w == 0 and v for w, v in zip(sum(rows, []), grad, strict=True))
    g, double, ext, anchor = file(raw, order, rows, rng, stats)
    seq = order+[n+x for x in order]
    mark, m = g.m.top, g.m

    def peak(q):
        return max(rank([ext[x] for x in a], b, q) for a, b in cuts(seq, depth(2*n)))

    assert peak(None) == 4
    for q, r in ((3, 3), (5, 4)):
        m.resume(mark)
        st = Counter()
        body = Lift(double, p, q, tensor, st)
        body.inspect(2*n*(p+2), st)
        assert st['rank'] == peak(q) == r
        paths = product(*(reversed(range(d)) for d in range(p, 0, -1)))
        body.case = raw, ext, anchor, rows, paths
        out = caller(g, double, p, body, rng, body.observe, st)
        assert next(paths, None) is None and st['replies'] == st['calls'] == factorial(p)
        assert m.peek(out) == total % q
        live = 0
        for i, v in enumerate(grad):
            a = m.peek(out+1+i)
            assert a == v % q and a*g.weight(i) % q == pins[i] % q
            live += a != 0
        assert live > 0  # Even at three, where the total vanishes.
        stats.update(st)
        stats.update(injection_gradients=len(grad))
        print('directed', q, r, total, body.count, st['replies'], live)


def check():
    tensor, rng, stats = coefficients(), Random(182646), Counter()
    for n in range(1, 4):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(arcs):
                if mask >> i & 1:
                    raw[x].append(y)
            small(raw, tensor, rng, stats)
    assert stats['files'] == 69 and stats['replies'] == 414
    dropped(tensor, rng, stats)
    assert stats['discarded_live_zero'] and stats['nonzero']
    assert stats['played'] == stats['restored']
    fields = ('files', 'repeats', 'replies', 'nonzero', 'port_pairs', 'discarded',
              'discarded_live', 'discarded_live_zero', 'injection_gradients',
              'descriptors', 'restored', 'tiles')
    print('lift', {k: stats[k] for k in fields})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
