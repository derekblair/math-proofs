"""Postorder rows on tape, five-way selection and short-port signed delivery.

Run with python3 -B. The keyed case and the large block family check the
selector only. The four short routes also have signed examples.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from check_archive import bank, c, recover, search
from check_joint import literal
from check_postorder import exact
from check_rediscover import select
from check_selector_tape import schedule, tree
from check_tickets import LocalSchedule, tickets
from check_twins import augment, automatic
from check_wire import Tape, decode, encode, unpack


class Resident(Tape):
    """One head. Both child results must be available for the two-row read."""
    def __init__(self, original):
        super().__init__(original)
        self.head = self.peak = 0

    def move(self, delta):
        self.head += delta
        assert 0 <= self.head <= len(self.data)
        self.peak = max(self.peak, self.head)
        self.cost += abs(delta)

    def transfer(self, length, image=None):
        sample = bytearray()
        for i in range(length):
            if image is None:
                sample.append(self.data[self.head])
            else:
                self.data[self.head] = image[i]
            self.cost += 1
            self.move(1)
        self.move(-length)
        return sample


def scan(shape, k, t, tape):
    """The recursive call returns no row. Only positive arities are stored."""
    width = t.bit_length()
    block = k*width

    def read(count):
        sample = tape.transfer(count*width)
        return [decode(sample[i*width:(i+1)*width]) for i in range(count)]

    def visit(node):
        if node is None:
            values = [min(t, 1)]*k
        else:
            b, left, right = node
            visit(left)
            tape.move(block)
            visit(right)
            tape.move(-block)
            pair = read(2*k)
            sums = [pair[i]+pair[k+i] for i in range(k)]
            values = []
            for a in range(1, k+1):
                power = 1 if a == 1 else b**a
                prev = sums[max(0, a-2)]
                values.append(min(t, max(sums[a-1], power*prev)))
        tape.transfer(block, b''.join(encode(x, width) for x in values))

    visit(shape)
    root = read(k)
    return [root[0], *root]


def dirty(rng, size):
    return bytes(48+rng.randrange(2) for _ in range(size))


def trial(shape, k, t, depth, original, stats):
    block = k*t.bit_length()
    space = (depth+1)*block
    tape = Resident(original)
    if not tape.probe(space):
        assert len(original) < space and tape.data == original
        assert tape.cost == 3*len(original)+1
        stats['early'] += 1
        return None
    root = scan(shape, k, t, tape)
    full = exact(shape, k)
    assert full[0] == full[1] and root == [min(t, x) for x in full]
    forks = (1 << depth)-1
    assert tape.cost == 3*space+1+6*block+forks*14*block
    assert tape.head == 0 and tape.peak == space
    assert len(tape.data) == len(original) and tape.data[space:] == original[space:]
    stats.update(scans=1, exact_fit=len(original) == space, fields=k+1,
                 zero_width=t == 0, tips=not depth, forks=forks, clipped=full[k] > t)
    return root[k], tape


def grid(stats, rng):
    def shape(d):
        return (rng.randrange(8), shape(d-1), shape(d-1)) if d else None

    for d, k, t in product(range(6), (1, 2, 3, 5, 8), (0, 1, 2, 3, 4, 7, 8, 15, 16, 255, 256)):
        root = shape(d)
        space = (d+1)*k*t.bit_length()
        original = dirty(rng, space+11)
        for size in sorted({0, max(0, space-1), space, space+11}):
            result = trial(root, k, t, d, original[:size], stats)
            assert (result is not None) == (space <= size)
        stats['trees'] += 1
    for n, k, m in product(range(257), range(3, 14), (1, 2, 127, 128)):
        answer = k*n*(((n*m)**k).bit_length()+1)
        for t in {0, min(1, n), n**3, max(0, n**3-1)}:
            assert (c(n)+1)*k*t.bit_length() <= answer
            stats['widths'] += 1


def issues(raw):
    """Count mixed labels against the original loopless incidences."""
    _, out, inc = augment(raw, [False]*len(raw))
    closed = [neighbors | {x} for x, neighbors in enumerate(out)]
    marked = [any(closed[x] == closed[y] for y in neighbors)
              for x, neighbors in enumerate(out)]
    left, right = automatic(augment(raw, marked), Counter())
    count = 0
    for xs, ys in zip(inc, out, strict=True):
        l = len({left[x] for x in xs})
        r = len({right[y] for y in ys})
        count += l*r+len(xs)*r+l*len(ys)
    assert count.bit_length() <= 2+3*len(raw).bit_length()
    return count


def transfers(raw, table, tape, stats):
    """Group decoded records only. The producer uses original incidences."""
    n = len(raw)
    h = n.bit_length()
    left, right = table[2:4]
    _, out, inc = augment(raw, [False]*n)

    def emit():
        for a, (xs, ys) in enumerate(zip(inc, out, strict=True)):
            ls, rs = {left[x] for x in xs}, {right[y] for y in ys}
            for i, j in product(ls, rs):
                yield i, j, a
            for x, j in product(xs, rs):
                yield left[x], j, x
            for i, y in product(ls, ys):
                yield i, right[y], y

    suffix = tape.data[3*h:]
    start = tape.cost
    groups = defaultdict(set)
    count = 0
    for z in emit():
        tape.transfer(3*h, b''.join(encode(x, h) for x in z))
        sample = tape.transfer(3*h)
        i, j, a = (decode(sample[k*h:(k+1)*h]) for k in range(3))
        assert (i, j, a) == z and max(z) < n
        groups[i, j].add(a)
        count += 1
    assert count == table[7] == issues(raw) and groups == table[4]
    assert tape.head == 0 and tape.data[3*h:] == suffix
    assert tape.cost-start == count*18*h
    stats.update(records=count, repeated=count-sum(map(len, groups.values())),
                 record_moves=tape.cost-start, batches=1)
    return (*table[:4], groups, *table[5:])


def layout(weights):
    n, k = len(weights[0]), len(weights)
    m = max([1]+[abs(x) for row in weights for x in row])
    radius = (n*m)**k
    count, out = (2*radius).bit_length(), radius.bit_length()+1
    width = c(search(count))
    seed, answer = width*count, n*k*out
    return radius, count, out, width, seed, answer, max(seed, answer)


def signed(route, raw, graph, weights, tape, original, stats):
    n, k = len(raw), len(weights)
    order = range(n)
    total, exact = literal(raw, order, weights)
    radius, count, out, width, seed, answer, port = layout(weights)
    before = tape.cost
    if not tape.probe(port):
        assert len(original) < port and tape.cost-before == 3*len(original)+1
        stats.update(late=1, changed_late=tape.data != original)
        return
    assert len(original) >= port
    stats.update(new_seed=tape.data[:seed] != original[:seed])
    packed = decode(tape.sample(seed))
    primes = bank(count)[:count]
    for q in primes:
        packed = ((packed << width)+q-1) % (1 << seed)
    moves = 0
    if route == 'ticket':
        table = tickets(raw, Counter(), small=False)
        assert 3*n.bit_length() <= answer
        table = transfers(raw, table, tape, stats)
        moves = 18*n.bit_length()*table[7]
        stats.update(marked_admissions=table[0] != list(map(set, raw)))
        sweep = LocalSchedule(table, k, Counter()).run
    else:
        sweep = schedule(route, raw, graph, k-2)
    residues = []
    for q in reversed(primes):
        packed, x = divmod(packed, 1 << width)
        assert x+1 == q
        z, values = sweep(weights, q)
        assert z == total % q
        residues.append([values[j, i] for j in range(k) for i in order])
    assert packed == 0
    recovered = [recover(radius, reversed(primes), col) for col in zip(*residues, strict=True)]
    bias = 1 << (out-1)
    tape.stamp(b''.join(encode(x+bias, out) for x in recovered))
    result = [x-bias for x, in unpack(tape.sample(answer), (out,))]
    assert result == [exact[j, i] for j in range(k) for i in order]
    assert tape.data[answer:] == original[answer:] and len(tape.data) == len(original)
    assert tape.cost-before == 3*port+1+3*seed+6*answer+moves
    stats.update(admissions=1, entries=len(result), negative=sum(x < 0 for x in result),
                 sweeps=len(primes), exact_port=len(original) == port)
    stats['signed_'+route] += 1


def host(raw, weights, stats, rng, deliver=False):
    n, k = len(raw), len(weights)
    previous, (u, v, t, mass), graph, *_ = select(raw, weights, Counter())
    issue = issues(raw)
    d = c(n)
    shape = tree(graph, tuple(range(n)), d)
    space = (d+1)*k*t.bit_length()
    sizes = {space}
    if deliver:
        answer, port = layout(weights)[-2:]
        assert space <= answer
        sizes.update((0, max(0, space-1), max(0, port-1), port, port+17))
    original = dirty(rng, max(sizes))
    for size in sorted(sizes):
        result = trial(shape, k, t, d, original[:size], stats)
        if result is None:
            assert size < space
            continue
        score, tape = result
        assert score == min(t, mass)
        route = ('ticket' if issue <= min(u, v, score) else 'open' if u <= min(v, score)
                 else 'mixed' if v <= score else 'walk' if score == t else 'keyed')
        assert route == ('ticket' if issue <= min(u, v, t, mass) else previous)
        if deliver:
            signed(route, raw, graph, weights, tape, original[:size], stats)
    stats.update([route])
    stats.update(hosts=1, ticket_ties=issue == min(u, v, t, mass),
                 ticket_wins=issue < min(u, v, t, mass))
    return route


def blocks(width, count):
    return [list(range((x//width ^ 1)*width, (x//width ^ 1)*width+width))
            for x in range(2*count*width)]


def slots(stats, rng):
    for n in range(5):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for j, (x, y) in enumerate(arcs):
                if mask >> j & 1:
                    raw[x].extend([y]*(1+j % 3))
            table = tickets(raw, Counter(), small=False)
            size = 3*n.bit_length()
            tape = Resident(dirty(rng, size))
            transfers(raw, table, tape, stats)
            assert tape.peak == (size if table[7] else 0)
    assert stats['repeated'] > 0


def selection(stats, rng):
    for n in range(5):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(arcs):
                if mask >> i & 1:
                    raw[x].extend([y]*(1+i % 3))
            host(raw, [[rng.choice((-2, 0, 1)) for _ in raw] for _ in range(3)], stats, rng)
    complete = [[y for y in range(4) if x != y] for x in range(4)]
    star = [list(range(1, 8))]+[[0]]*7
    for raw, p, expected in (([], 1, 'ticket'), ([[]], 1, 'ticket'),
                             ([[1, 1], [2], []], 1, 'walk'), (blocks(2, 1), 1, 'walk'),
                             (complete, 1, 'mixed'), (blocks(3, 1), 1, 'open'),
                             (complete+[[]]*4, 1, 'ticket'),
                             (star, 1, 'ticket'), (blocks(3, 1)+[[], []], 3, 'ticket')):
        weights = [[-2]*len(raw)]+[[1]*len(raw)]*(p+1)
        assert host(raw, weights, stats, rng, True) == expected
    assert issues(star) == 36 == min(select(star, [[1]*8]*3, Counter())[1])
    assert issues(complete+[[]]*4) == 28 < min(select(complete+[[]]*4, [[1]*8]*3, Counter())[1])
    assert host(blocks(16, 4), [[1]*128]*3, stats, rng) == 'keyed'
    raw = blocks(64, 2)
    raw.extend([256+y for y in row] for row in blocks(4, 32))
    assert issues(raw) == 512+2*sum(map(len, raw)) == 35328
    assert host(raw, [[1]*512]*5, stats, rng) == 'ticket'
    assert all(stats[k] for k in ('new_seed', 'changed_late', 'signed_walk', 'signed_mixed',
                                  'signed_open', 'signed_ticket', 'negative', 'ticket_wins',
                                  'marked_admissions'))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for run in (grid, slots, selection):
        totals = Counter()
        run(totals, Random(182861))
        print(run.__name__, dict(totals))
