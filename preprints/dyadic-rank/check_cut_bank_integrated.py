"""Run with python3 -B. From an interleaved file to compact signed pins.

Use the direct pair callee on the doubled host. Derive its allocation from
the dimensions. Store the adjacency bits, collision workspace and current
middle list in the first three spans. Reuse the future playback space for
the callee and a single moved copy. The final adjoint for each site goes
straight from the register span to the CRT update.

The reference caller checks the length, staged words and frames. Only
the comparison code uses the returned graph rows or integer injections.
Control, order and initialization lists, local index arithmetic and field
operations in playback use Python. This tests a direct implementation.
The fast rank-48 compiler and its asymptotic bound remain separate.
"""
from collections import Counter
from functools import lru_cache
from math import factorial
from random import Random
from unittest.mock import patch

import check_cut_bank_choices as choices
import check_cut_bank_reserve as reserve
import check_cut_word_pivot as arithmetic
from check_bias_readback import adc
from check_cut_bank_acquire import Meter, encode, read
from check_cut_bank_capacity import plan
from check_cut_bank_finish import Finish, reduce_word
from check_cut_bank_input import view
from check_cut_bank_moment import records
from check_cut_bank_pipeline import Region, Shared, lengths, source_words
from check_cut_bank_translate import play
from check_cut_link import compile_caller
from check_cut_odd import screen
from check_cut_padding import padded
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_cut_source import encode as pack


def capacity(n, p, body):
    """Length of the signed caller for a body of the indicated length."""
    a = (2*n*(p+2)+3).bit_length()
    calls = factorial(p)
    edges, merges, *_ = choices.counts(p, n)
    # The k surviving groups cost n*(2+3*p-2*k) extra initializers.
    # Sum k across leaves by subtracting the number of merged digits.
    init = calls*((1 << a)+n*(2+p))+2*n*merges
    internal = edges-calls+1
    length = init+calls*(body+2)+4*internal+calls-1
    scratch = 2*(1 << a)+3*2**p
    for j in range(1, p+1):
        scratch = j*scratch+2
    return a, scratch, length


def adjacency(slab, n, e, packet, anchor, stats):
    """Read the surviving packet prefix. Repeated edges set the same bit."""
    m = 2*n
    data = view(n, (n+e)*n.bit_length(), packet)
    pos = 0
    for x in range(n):
        for _ in range(e+1):
            y, pos = data.transfer(pos)
            if y is None:
                break
            slab.word(0, m*x+y, 1, 1)
        else:
            raise AssertionError("missing row terminator")
        slab.word(0, m*x+anchor, 1, 1)
        slab.word(0, m*anchor+x, 1, 1)
    assert pos == (n+e)*n.bit_length() and data.cost == (n+e)*data.read
    slab.audit({0: (0, e+m)}, {0: 1})
    stats.update(packet=data.cost, edge_sets=e+m)


def callee(slab, n, p, a, limit, stats):
    """Emit sorted two-step descriptors and consume each p times in place."""
    m, s, w = 2*n, 2*n*(p+2), (2*n).bit_length()
    local = Region(slab, 3+3*a, 0, limit+1)

    def put(op, j, z):
        gate = (op, j, z, None) if op == 'const' else (op, j, j, z)
        local.push(pack(a, gate))

    # Save input zero before using it as the working sum.
    put('add', s+2, 0)
    pairs = entries = 0
    for x in range(m):
        for y in range(m):
            if x == y:
                continue
            count = 0
            for z in range(m):
                left = slab.word(0, x*m+z, 1)
                right = slab.word(0, z*m+y, 1)
                if left & right:
                    slab.word(2, count, w, z)
                    count += 1
            if not count:
                continue
            pairs += 1
            entries += count
            assert count <= n
            put('const', s+1, 1)
            put('mul', s+1, x or s+2)
            put('mul', s+1, m+y)
            for i in range(2, p+2):
                put('const', 0, 0)
                for j in range(count):
                    put('add', 0, i*m+slab.word(2, j, w))
                put('mul', s+1, 0)
            put('add', s, s+1)
    # Exercise the namespace carry and the private overwrite of Section 573.
    last = (1 << a)-1
    put('const', last, 1)
    put('mul', last, s)
    put('const', s, 1)
    put('mul', s, last)
    put('const', 0, -1)
    local.push(5 << (3*a))
    probes = 2*m*m*(m-1)
    assert pairs <= n*(n+1) and local.n-1 == 6+(4+2*p)*pairs+p*entries
    slab.audit({0: (probes, 0), 2: (p*entries, entries)}, {0: 1, 2: w})
    stats.update(probes=probes, active=pairs, entries=entries, rereads=p*entries)
    return local


def producer(slab, n, p, anchor, local, a, temp, w, rng, stats):
    """Redirect collision digits, endpoints and successor links into span one."""
    bank = slab.counter()
    region = range(0)

    class Workspace(choices.Workspace):
        def __init__(self, p, rng):
            nonlocal region
            super().__init__(p, rng)
            lo, hi = slab.spans[1]
            assert self.end+1 <= hi-lo
            region = range(self.base, self.end)
            self.data = memoryview(slab.data)[lo:hi]
            self.guard = bytes(self.data[:self.base]), bytes(self.data[self.end:])

        def io(self, pos, width, value):
            assert self.base <= pos <= pos+width <= self.end
            self.bits += width
            if value is None:
                return sum(bank.word(1, pos+j, 1) << j for j in range(width))
            assert 0 <= value < 1 << width
            for j in range(width):
                bank.word(1, pos+j, 1, value >> j & 1)

    with patch.object(choices, 'Workspace', Workspace):
        yield from source_words(n, p, anchor, local, a, temp, w, rng, stats)
    edges, merges, digits, endpoints, links = choices.counts(p, n)
    v, u = p.bit_length(), (2*p-2).bit_length()
    bits = digits*v+(endpoints+links)*u
    # Every edge writes one digit. The replay writes 2p initial endpoints,
    # then two endpoints per digit and two links per merged digit.
    writes = edges*v+(4*p*factorial(p)+2*merges)*u
    bank.audit({1: (bits-writes, writes)}, {1: 1})
    # Restore the zero span before playback checks its untouched neighbors.
    assert len(region) == p*v+(4*p-2)*u
    for pos in region:
        bank.word(1, pos, 1, 0)
    bank.audit({1: (0, len(region))}, {1: 1})
    stats.update(choice_bits=bits, clear_bits=len(region), choice_access=bank.stats['access'])


def access(slab, finish, stats, w, size):
    """Recount all absolute word accesses. Exclude independent observations."""
    rate = finish.rate
    runs, gates = slab.stats['runs'], slab.stats['gates']
    graph = (stats['edge_sets']+stats['probes'])*rate(0, 1)
    graph += (stats['entries']+stats['rereads'])*rate(2, (2*finish.n).bit_length())
    playback = 2*(gates+runs)*rate(4, 3+3*w)
    playback += (4*gates+2*runs)*rate(6, 2+3*w+2*finish.b)
    playback += (7*slab.stats['binary']+runs*(1+2*size)+2*gates)*rate(5, finish.b)
    assert slab.stats['access'] == graph+playback+finish.stats['access']
    extras = stats['choice_access']+stats['cache_access']+stats['moved_access']
    return dict(graph=graph, playback=playback, total=slab.stats['access']+extras)


def check():
    n, p, limit, r = 5, 3, 2, 2
    rng = Random(182615)
    raw = [[2, 3, 4, 2], [], [1, 1], [1], [1]]
    order = [4, 1, 0, 3, 2]
    rows = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
    pairs = [(x, y) for x, row in enumerate(raw) for y in row]
    for j, x in enumerate(order):
        pairs.insert(2*j, (n, x))
    src = encode(n, limit, sum(rows, []), pairs)
    cfg = plan(n, p, r, limit, len(src), Counter())
    s, radius = n*(2+p), (n*limit)**(p+2)
    primes, b, _ = screen((2*radius).bit_length())
    wide = b*len(primes)+1
    # At most n+1 nonisolated vertices, at most n middle images per pair.
    bound = 6+n*(n+1)*(4+2*p+p*n)
    a, scratch, L = capacity(n, p, bound)
    assert b == cfg['b'] and scratch <= L <= cfg['L']
    sizes = lengths(n, cfg['e'], p, r, L, b, wide)
    assert sum(sizes) <= cfg['slab']
    slab, packet = Shared(sizes, rng), [1]*cfg['packet']
    meter, stats = Meter(), Counter()
    graph, seq, e = read(n, p, limit, src, slab.data, packet, cfg['A'], meter)
    assert (graph, seq, e) == (raw, order, cfg['e'])
    setup = slab.install(sizes)
    observer = slab.counter()
    anchor = n+seq[n//2]
    adjacency(slab, n, e, packet, anchor, stats)
    guard = bytes(slab.data[:sizes[0]]), bytes(slab.data[sum(sizes):])

    # The reference program is consumed only by the instruction, frame and
    # result checks in play. It supplies no fields to source_words.
    aux = Counter()
    ext, ref_anchor = padded(graph, seq, p, aux)
    assert max(rank([ext[x] for x in xs], ys)
               for xs, ys in cuts(seq+[n+i for i in seq], depth(2*n))) == r
    oracle = list(records(compile_caller(ext, ref_anchor, p, aux)))
    total, grad, pins = reference(raw, rows, aux)
    assert total == -4 and min(pins) < 0 and anchor == ref_anchor
    print('layout', dict(file=len(src), packet=len(packet), body_limit=bound, limit=L,
                         bits=sum(sizes), acquire=meter.cost, install=setup), flush=True)
    finish = Finish(slab, n, p, b, wide, radius)
    w = (s+scratch-1).bit_length()
    for q in reversed(primes):
        local = callee(slab, n, p, a, bound, stats)
        assert capacity(n, p, local.n-1)[2] == len(oracle) <= L
        temp = Region(slab, 3+3*w, local.stop, local.n-1)
        assert temp.stop <= (len(oracle)+1)*(2+3*w+2*b)
        stream = producer(slab, n, p, anchor, local, a, temp, w, rng, stats)
        fields, field = Meter(), arithmetic.Words(q, b)
        h = limit.bit_length()

        def weight(i):
            word = fields.word(cfg['A'], src, i*(h+1), h+1)
            value = reduce_word(field, word >> 1, h)
            neg = field.minus(0, value)
            return neg if word & 1 else value

        values = [weight(i) for i in range(s)]+[0]*scratch
        result, adj = play(slab, oracle, b, q, values, s, [], source_words=stream)
        assert result == total % q and not adj
        calls = factorial(p)
        local.audit(calls*local.n, local.n)
        temp.audit(calls*temp.limit, calls*temp.limit)
        # Read the physical adjoints directly. Independent observations below
        # never feed back into the next round.
        finish.step(q, weight)
        assert fields.cost == 2*s*(h+1)*(2*cfg['A']+1)
        assert field.columns == 2*s*(2*h+1)*field.add
        assert [observer.word(5, i, b) for i in range(s)] == [x % q for x in grad]
        assert [observer.word(7, i, wide) for i in range(s)] == [
            (x+radius) % finish.modulus for x in pins]
        observer.audit({5: (s, 0), 7: (s, 0)}, {5: b, 7: wide})
        stats.update(weights=2*s, weight_read=fields.cost, weight_columns=field.columns,
                     cache_access=local.slab.stats['access'], moved_access=temp.slab.stats['access'],
                     adjoints=s, residues=s)
    tail = bytes(slab.data[slab.spans[7][0]+cfg['output']:])
    finish.compact()
    for i in rng.sample(range(s), s):
        assert finish.read(*divmod(i, n)) == pins[i]
    assert bytes(slab.data[slab.spans[7][0]+cfg['output']:]) == tail
    assert (slab.data[:sizes[0]], slab.data[sum(sizes):]) == guard
    assert finish.out*s == cfg['output'] and stats['calls'] == factorial(p)*len(primes)
    assert slab.stats['queries'] == 0 and slab.stats['gates'] == len(primes)*len(oracle)
    print('producer', dict(stats), flush=True)
    print('playback', dict(rounds=len(primes), body=local.n-1, caller=len(oracle),
                           gates=slab.stats['gates'], total=total, negative=sum(x < 0 for x in pins)))
    print('recovery', dict(finish.stats))
    print('absolute', access(slab, finish, stats, w, s+scratch))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    # Equal adder inputs have equal output and charge on each invocation.
    ripple = lru_cache(maxsize=524288)(adc)
    with patch.object(reserve, 'adc', ripple), patch.object(arithmetic, 'adc', ripple):
        check()
