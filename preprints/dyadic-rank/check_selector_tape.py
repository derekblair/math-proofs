"""Run the postorder tape and reuse its dirty prefix for the selected short port."""
from collections import Counter
from itertools import product
from random import Random

from check_archive import bank, c, recover, search
from check_joint import literal
from check_postorder import Stack, compute
from check_rank_scale import scale
from check_rediscover import select
from check_template import checked_plan
from check_twins import TwinSchedule, augment, automatic
from check_wire import Tape, decode, encode, unpack


def bounds(stats):
    for n, k, m in product(range(257), range(3, 14), (1, 2, 127, 128)):
        d = c(n)
        y = k*n*((n*m)**k).bit_length()+k*n
        assert 3*d <= 2*n and d*(k+1) <= k*n
        for t in {0, 1 if n else 0, n**3, max(0, n**3-1)}:
            row = (k+1)*t.bit_length()
            stack = d*row
            assert stack <= y and row <= (k+1)*3*n.bit_length()
            move = 3*stack+1+((1 << d)-1)*8*row
            h = n.bit_length()
            width = (k+1)*3*h
            assert move <= (n+1)*(3*h*width+1+16*width)
            stats['widths'] += 1
    for p, r in product(range(3, 51), range(1, 65)):
        for v in range(p+1):
            if 10*v+p//2 <= 5*p:
                assert r**(2*v) <= scale(r, p)
                assert (6*(r+1)**v+1)**2 <= (6*2**v+1)**2*scale(r, p)
                stats['powers'] += 1


def tree(graph, order, d):
    if not d:
        return None
    a, b = order[:len(order)//2], order[len(order)//2:]
    letters = {frozenset()}
    for s, t in ((a, b), (b, a)):
        letters.update(frozenset(graph[x]).intersection(t) for x in s)
    return len(letters), tree(graph, a, d-1), tree(graph, b, d-1)


def schedule(route, raw, graph, p):
    stats = Counter()
    n = len(raw)
    if route == 'walk':
        plan = checked_plan(graph, p, stats)

        def output(weights, q):
            b = q.bit_length()
            return plan.sweep(weights, q, b, plan.initialize(b, stats), stats)
    else:
        if route == 'open':
            data = augment(graph, [False]*n)
        else:
            assert route == 'mixed'
            ids = automatic(augment(raw, [True]*n), stats)[0]
            data = augment(raw, [any(ids[x] == ids[y] for y in row)
                                 for x, row in enumerate(raw)])
        plan = TwinSchedule(data, *automatic(data, stats), p, stats)

        def output(weights, q):
            return plan.run(weights, q, stats=stats)
    return output


def test(raw, weights, rng, stats):
    n, k = len(raw), len(weights)
    order = tuple(range(n))
    expected, (u, v, t, mass), graph, *_ = select(raw, weights, Counter())
    total, exact = literal(raw, order, weights)
    d = c(n)
    shape = tree(graph, order, d)
    row = (k+1)*t.bit_length()
    height = d*row
    radius = (n*max([1]+[abs(x) for r in weights for x in r]))**k
    count, out = (2*radius).bit_length(), radius.bit_length()+1
    width = c(search(count))
    seed, answer = width*count, n*k*out
    port = max(seed, answer)
    assert height <= answer <= port
    dirty = bytes(rng.randrange(2) for _ in range(port+17))
    for m in sorted({0, max(0, height-1), height, max(0, port-1), port, port+17}):
        original = dirty[:m]
        stack = Stack(original)
        if not stack.probe(height):
            assert m < height <= port and stack.cells == original and stack.cost == 3*m+1
            stats['early'] += 1
            continue
        result = compute(shape, k, t, stack)[k]
        assert result == min(t, mass) and stack.head == 0
        assert stack.cells[height:] == original[height:]
        assert stack.cost == 3*height+1+((1 << d)-1)*8*row
        route = ('open' if u <= min(v, result) else 'mixed' if v <= result else
                 'walk' if result == t else 'keyed')
        assert route == expected and route != 'keyed'
        # Convert the model's 0/1 bytes to the ASCII convention of the wire model.
        tape = Tape(bytes(48+x for x in stack.cells))
        if not tape.probe(port):
            assert height <= m < port and tape.cost == 3*m+1
            stats.update(late=1, changed_before_refusal=original != stack.cells)
            continue
        assert m >= port
        packed = decode(tape.sample(seed))
        stats.update(new_seed=original[:seed] != stack.cells[:seed])
        primes = bank(count)[:count]
        for q in primes:
            packed = ((packed << width)+q-1) % (1 << seed)
        sweep = schedule(route, raw, graph, k-2)
        residues = []
        for q in reversed(primes):
            packed, x = divmod(packed, 1 << width)
            assert x+1 == q
            z, values = sweep(weights, q)
            assert z == total % q
            residues.append([values[j, i] for j in range(k) for i in order])
        assert packed == 0
        recovered = [recover(radius, reversed(primes), column)
                     for column in zip(*residues, strict=True)]
        bias = 1 << (out-1)
        tape.stamp(b''.join(encode(x+bias, out) for x in recovered))
        read = [x-bias for x, in unpack(tape.sample(answer), (out,))]
        assert read == [exact[j, i] for j in range(k) for i in order]
        assert tape.data[answer:] == bytes(48+x for x in original[answer:])
        assert len(tape.data) == m and tape.cost == 3*port+1+3*seed+6*answer
        stats.update([route])
        stats.update(admitted=1, entries=len(read), negative=sum(x < 0 for x in read),
                     sweeps=len(primes), seed_larger=seed > answer, exact_fit=port == m)


def tests():
    stats, rng = Counter(), Random(182851)
    bounds(stats)
    for n in (0, 1, 3, 5, 7):
        full = [[y for y in range(n) if x != y] for x in range(n)]
        path = [[x+1, x+1] if x+1 < n else [] for x in range(n)]
        for raw in (full, path):
            test(raw, [[-2]*n, [1]*n, [1]*n], rng, stats)
    n = 8
    blocks = [[y for y in range(n) if x//4 != y//4] for x in range(n)]
    test(blocks, [[-1]*n]+[[1]*n]*4, rng, stats)
    blocks[0].extend([1, 1])
    blocks[1].append(0)
    test(blocks, [[-1]*4+[0]*4, [1]*4+[0]*4]+[[0]*4+[1]*4]*3, rng, stats)
    assert all(stats[x] for x in ('new_seed', 'walk', 'open', 'mixed', 'negative',
                                   'changed_before_refusal', 'early', 'late'))
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('postorder and short port', dict(tests()))
