"""Finite inverse, stack, reuse and prime cursor checks. Run with python3 -B and assertions."""
from collections import Counter, deque
from functools import cache, partial
from itertools import permutations, product
from math import factorial, prod
from random import Random

from check_archive import bank, c, search
from check_controller import check_run
from check_deferred import invert, stream
from check_direct import adc, before, costs, write
from check_measured import contract, sieve
from check_opening import check_fee
from check_ram import Engine, Ram, pop, push
from check_shared import dimensions, inverse
from check_tiled import coefficients


# A frame is (size, body), a sequence is (None, left, right).
def seq(x, y):
    return None, x, y


def copies(p, k):
    q = ()
    for _ in range(k):
        q = seq(p, q)
    return q


def crop(d):
    m, plan = 1, (0, ())
    while m < d:
        plan = 50*m*m, copies(plan, 48)
        m *= 4
    return m*m, plan


@cache
def plan(d):
    if d == 1:
        return 0, ()
    sub, square = plan(d//2), crop(d)
    return 31*d*d, seq(copies(seq(sub, copies(square, 2)), 3),
                       seq(sub, copies(square, 12)))


def survey(p, L, cap, slots):
    """Visit the plan directly, retaining only right branches and frame sizes."""
    limit = 1 << L
    assert 0 <= cap < limit and slots >= 0
    pending = []
    x = high = charge = 0
    while True:
        charge += 1
        if p:
            if len(pending) == slots:
                return None
            n = p[0]
            if n is None:
                pending.append((None, p[2]))
            else:
                assert 0 <= n < limit
                step = push(L, cap, x, n)
                if step is None:
                    return None
                x, fee = step
                if adc(L, high, limit-1-x, 1) < limit:
                    high = x
                charge += fee + (2*L+2) + (L+1)
                pending.append((n, ()))
            p = p[1]
            continue
        while pending:
            n, p = pending.pop()
            if n is None:
                break  # The right branch reuses the sequence's slot.
            step = pop(L, x, n)
            if step is None:
                return None
            x, fee = step
            charge += fee + (L+1)
        else:
            assert x == 0
            return high, charge+1


def check_survey():
    stats = Counter()
    assert survey((), 0, 0, 0) == (0, 2)
    assert survey((0, ()), 0, 0, 0) is None
    assert survey(seq((), ()), 0, 0, 0) is None
    for L in range(4):
        for a, b, t, cap in product(range(1 << L), repeat=4):
            # Same numbers of visits and moves, different live continuations.
            for p, slots, peak in (
                (seq((a, (b, ())), (t, ())), 3, max(a+b, t)),
                (seq((a, ()), (b, (t, ()))), 2, max(a, b+t)),
            ):
                got = survey(p, L, cap, slots)
                if peak > cap:
                    assert got is None
                    stats['overflow' if peak >= 1 << L else 'capacity'] += 1
                else:
                    assert got == (peak, 7+3*(7*L+9))
                    assert survey(p, L, cap, slots-1) is None
                    stats.update(accepted=1, short_stack=1)
    # No continuation accumulates along this right spine.
    assert survey(copies((1, ()), 4096), 1, 1, 2) == (1, 2+4096*19)
    print('survey', stats)


def compile_plan(p, stream):
    if not p:
        return 1
    if p[0] is None:
        return 1+compile_plan(p[2], stream)+compile_plan(p[1], stream)
    stream.appendleft(("pop", p[0]))
    nodes = 1+compile_plan(p[1], stream)
    stream.appendleft(("push", p[0]))
    return nodes


def replay(p, ram, stats):
    stream = deque()
    visits = compile_plan(p, stream)
    assert list(stream) == ram.trace
    high = x = bill = 0
    for action, n in stream:
        x, fee = push(ram.L, ram.cap, x, n) if action == "push" else pop(ram.L, x, n)
        high = max(x, high)
        bill += fee
    assert (x, high, bill, len(stream)) == (ram.top, ram.high, ram.bill, ram.steps)
    assert x == 0 and high <= ram.cap
    charge = visits+2*(ram.L+1)*len(stream)+bill+1
    assert charge <= 2+(4*ram.L+8)*ram.steps
    stats.update(reference_control=charge, visits=visits, instructions=len(stream))
    return high, charge


def check(A, engine, alias):
    q, d, stats = engine.q, len(A), engine.stats
    space, steps, spare, unused = inverse(engine.B, d)
    cols, moves = costs(engine.B, c(d))
    out = 1 if alias else 2+d*d
    a = Ram(c(space+1), out+d*d+3, space)
    view = a.store(1, d, d, lambda i, j: A[i][j])
    before = a.data.copy()
    a.accesses = 0
    crops, pivots = stats['crops'], stats['pivots']
    read = engine.quadrant(a, d, view, out)
    assert a.accesses <= a.moves
    assert (a.cols, a.moves, a.steps) == (cols-spare, moves-unused, steps)
    assert a.high == a.cap
    assert stats['crops']-crops == 18*(stats['pivots']-pivots)
    assert before[:out] == a.data[:out] and before[out+d*d:a.base] == a.data[out+d*d:a.base]
    assert before[a.base+space:] == a.data[a.base+space:]
    assert survey(plan(d), a.L, space, 4*c(d)+6) == replay(plan(d), a, stats)
    a.data[a.base:a.base+space] = [-1]*space
    X = [[read(i, j) for j in range(d)] for i in range(d)]

    def mul(U, V):
        return [[sum(u*v for u, v in zip(row, col, strict=True)) % q for col in zip(*V)]
                for row in U]

    assert mul(mul(A, X), A) == A
    det, ref = invert(A, q)
    if det:
        assert X == ref
    stats.update(cases=1, singular=not det, alias=alias, binary=q == 2, accesses=a.accesses-d*d)


def directory_plan(directory, depth):
    rows = iter(directory)

    def block():
        src, _, _, ids, _ = next(rows)
        x, s = len(src), len(ids)
        d = 1 << c(s)
        t = (x+s-1)//s if s else 0
        return 2*x*s+d*d+(t+2)*s*s, seq(plan(d), copies(crop(s), t))

    def tree(h):
        if not h:
            return ()
        return seq(seq(tree(h-1), tree(h-1)), seq(block(), block()))

    result = tree(depth)
    assert next(rows, None) is None
    return result


def copy_prefix(ram, q, B, L):
    """One tape-width cursor indexes both the source and the packed result."""
    limit = 1 << L
    assert 0 <= ram.base < limit and q <= 1 << B
    i = packed = transfers = control = 0
    while True:
        control += L+1
        if adc(L, i, limit-1-ram.base, 1) >= limit:
            break
        assert i < ram.base
        assert ram.tags[i] is not None
        value = ram.data[i]
        assert 0 <= value < q  # Check the raw word before any masking or reduction.
        packed |= value << (B*i)
        transfers += 2
        i = adc(L, i, 1, 0)
        control += L
        assert i <= ram.base
    assert i == ram.base and packed.bit_length() <= i*B
    return packed, transfers, control


def check_copy():
    stats = Counter()
    for L in range(8):
        for words in range(1 << L):
            ram = Ram(0, words, 0)
            ram.store(0, 1, words, lambda _, i: (i+1) % 2)
            packed, transfers, control = copy_prefix(ram, 2, 1, L)
            assert packed == sum(1 << i for i in range(0, words, 2))
            assert transfers == 2*words and control == words*(2*L+1)+L+1
            stats.update(lengths=1, words=words, tests=words+1, control=control)
    print('copy cursor', stats)


def pack_answers(ram, q, B, H, n, r, stats):
    """Copy the prefix as fixed-width fields, then invalidate the pass array."""
    words = ram.base
    assert words <= H*n*r
    # The two arrays have separate address spaces and coexist during copying.
    live = words+ram.cap+words
    assert live <= 2*H*n*r+1+256*n*r
    packed, transfers, control = copy_prefix(ram, q, B, c(H*n*n+1))
    ram.data[:] = [-1]*len(ram.data)
    stats.update(packed_words=words, packed_bits=words*B, copy_transfers=transfers,
                 copy_control=control, empty_prefix=words == 0, packed_at_two=words if q == 2 else 0)
    stats['peak_words'] = max(stats['peak_words'], live)

    def read(i):
        assert 0 <= i < words
        return (packed >> (B*i)) & ((1 << B)-1)
    return read, transfers, control


def opener(tensor):
    def open_tape(graph, archive, old, q, b, alpha, stats):
        n = len(graph)
        directory, tape, L, size = archive
        engine = Engine(n, q, b, tensor, stats)
        depth, bound = c(n), 1+256*n*n
        cap = size-len(tape)
        assert cap == 1+256*max((code >> L for *_, code in directory), default=0)
        ram = Ram(c(bound+1), len(tape), cap)
        r = max((len(row[3]) for row in directory), default=0)
        assert size <= c(n)*n*r+1+256*n*r
        ram.data[:size] = [0]*size
        # The caller also uses 'tiles' for the later moment traversal.
        # Compare the increments within this pass to the directory alone.
        before = stats.copy()
        tiles = pivots = covered = 0
        for src, _, D, ids, code in directory:
            s = len(ids)
            pivots += (4**c(s)-1)//3
            tiles += (len(src)+s-1)//s if s else 0
            length, offset = divmod(code, 1 << L)
            assert D % q and length == len(src)*s and offset == covered
            engine.place(ram, len(src), ids, tape, offset, alpha)
            covered += length
        assert covered == len(tape)
        delta = stats-before
        assert delta['pivots'] == pivots and delta['tiles'] == tiles
        assert delta['crops'] == 18*pivots+tiles
        assert delta['scalar_products'] == delta['crops']+47*delta['tensor_nodes']
        stats.update(projection_tiles=tiles)
        # Reconstruct the exact plan only after the pass, as an independent check.
        p = directory_plan(directory, depth)
        high, charge = survey(p, ram.L, bound, 2*depth+4*c(n)+6)
        assert (high, charge) == replay(p, ram, stats)
        assert high == max((dimensions(engine.B, len(src), len(ids))[0]
                            for src, _, _, ids, _ in directory), default=0)
        assert high <= cap
        stats.update(unused_words=cap-high, size_reads=1)
        read, transfers, control = pack_answers(ram, q, engine.B, depth, n, r, stats)
        # The opening theorem allows any heap transfer width. Exercise two.
        cheap, wide = (check_fee(n, b, w, alpha, directory, ram, charge, transfers, control)
                       for w in (1, 64))
        assert cheap <= wide
        stats.update(opening_fees=2)
        edges = {}
        for (src, dst, D, ids, code), ref in zip(directory, old, strict=True):
            offset, s = code % (1 << L), len(ids)
            columns = []
            for j, key in enumerate(ids):
                f = {v: read(offset+i*s+j) for i, v in enumerate(src)}
                assert all(f[v]*D % q == ref[3][1][i][j] % q for i, v in enumerate(src))
                columns.append((f, {v: int(v in graph[src[key]]) for v in dst}))
            for i, j in product(src, dst):
                assert sum(f[i]*g[j] for f, g in columns) % q == int(j in graph[i])
            edges[src, dst] = columns
        stats.update(openings=1, initial_words=size, at_two=q == 2)
        return edges
    return open_tape


def stream_cases():
    rng = Random(18245)
    for n in range(8):
        order = tuple(rng.sample(range(n), n))
        graph = [[j for j in order if i != j and rng.randrange(3)
                  for _ in range(1+rng.randrange(2))] for i in range(n)]
        for mode in ('off_diagonal', 'diagonal', 'inject'):
            yield graph, order, rng, mode
    for n in (5, 6, 7):
        graph = [[j for j in range(n) if j != i] for i in range(n)]
        yield graph, tuple(range(n)), rng, 'copies'


def check_streams(tensor):
    stats = Counter()
    opening, prepare = opener(tensor), partial(write, reserve=True)
    for graph, order, rng, mode in stream_cases():
        stream(graph, order, tensor, rng, stats, mode, 16, prepare=prepare, opening=opening)
    assert stats['banks'] == stats['openings']
    assert stats['crops'] == 18*stats['pivots']+stats['projection_tiles']
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    assert all(stats[k] for k in ('negative', 'at_two', 'two_excluded', 'empty', 'edge_sets'))
    assert stats['empty_prefix'] and stats['packed_at_two']
    assert stats['copy_transfers'] == 2*stats['packed_words']
    assert stats['reservations'] == stats['writes'] == 27
    assert stats['size_reads'] == stats['openings']
    assert stats['comparisons']*2 == stats['fields']
    print('addressed streams', stats)
    return stats


def fill(ram, a, B, stats):
    """Charge the size fetch, all zero writes and the terminating comparison."""
    size = ram.base+ram.cap
    assert size < 1 << a
    i = control = 0
    while before(a, i, size):
        assert i < size and ram.data[i] >= 2**31
        ram.data[i] = 0
        i = adc(a, i, 1)
        control += 2*a+1
    control += a+1
    assert i == size
    charge = 2*a+1 + i*(B+a+1) + control
    assert charge == 2*a+1 + size*(B+3*a+2) + a+1
    stats.update(size_reads=1, initialized=i, fill_control=control, fill_fee=charge)


class CurrentColumn:
    """A view invalidated by the next write. Tags are checker metadata."""
    def __init__(self, ram, src, addr, stride):
        self.ram, self.src, self.addr, self.stride = ram, src, addr, stride
        self.tag = ram.tags[addr]
        assert self.tag is not None

    def __getitem__(self, vertex):
        i = self.addr+self.src.index(vertex)*self.stride
        assert i < self.ram.base and self.ram.tags[i] is self.tag
        return self.ram.data[i]


def current_edges(graph, archive, old, ram, engine, a):
    directory, tape, L, size = archive
    q = engine.q
    ram.trace.clear()
    for src, _, _, ids, code in directory:
        engine.place(ram, len(src), ids, tape, code % (1 << L), a)
    assert ram.top == 0 and ram.base+ram.cap == size
    edges = {}
    for (src, dst, D, ids, code), ref in zip(directory, old, strict=True):
        offset, s = code % (1 << L), len(ids)
        columns = []
        for j, key in enumerate(ids):
            f = CurrentColumn(ram, src, offset+j, s)
            for i, v in enumerate(src):
                assert 0 <= f[v] < q and f[v]*D % q == ref[3][1][i][j] % q
            columns.append((f, {v: int(v in graph[src[key]]) for v in dst}))
        edges[src, dst] = columns
    return edges


def prime_stream(qs, b, stats):
    """Pack screened primes in order. One carry both tests and decrements the cursor."""
    t, width = len(qs), b+1
    L = c(t+1)
    limit, transfer = 1 << L, width+L+1
    packed = pos = charge = 0
    for i, q in enumerate(qs):
        assert pos == i < t and 2 <= q <= 1 << b
        packed |= q << (width*pos)
        pos = adc(L, pos, 1)
        assert pos < limit
        charge += 1+width+transfer+L
    charge += 1  # Empty list test.
    assert pos == t and packed.bit_length() <= width*t
    for reads in range(t+1):
        carry, addr = divmod(adc(L, pos, limit-1), limit)
        charge += L+1
        if not carry:
            assert pos == 0 and reads == t
            break
        assert addr == pos-1 == t-reads-1 and 0 <= addr < t
        q = (packed >> (width*addr)) & ((1 << width)-1)
        charge += transfer
        assert q == qs[-reads-1]
        pos = addr
        yield q
    else:
        raise AssertionError('prime cursor did not stop')
    assert charge == 1+t*(width+transfer+L+1)+t*(transfer+L+1)+L+1
    stats.update(prime_tables=1, prime_bits=t*width, prime_writes=t, prime_reads=reads,
                 prime_tests=reads+1, prime_fee=charge)
    stats['peak_prime_bits'] = max(stats['peak_prime_bits'], t*width)


def check_prime_stream():
    stats = Counter()
    for t in range(1 << 8):
        qs = bank(16)[:t]
        assert len(qs) == t
        b = c(qs[-1]) if t else 0  # At t=1 the prime 2 needs both bits.
        assert list(prime_stream(qs, b, stats)) == list(reversed(qs))
    print('prime cursor', stats)


def reuse(graph, order, rng, mode, tensor, stats, *, dirty=False, controller=None):
    n, p, alpha = len(order), 3, 16
    H, copies = c(n), mode == 'copies'
    inject, diag, M = copies or mode == 'inject', mode == 'diagonal', 1 if copies else 2
    u, v, *rows = [[1 if copies else rng.randint(-M, M) for _ in order] for _ in range(p+2)]
    A = [[int(j in row) for j in range(n)] for row in graph]
    archive, old = write(graph, order, alpha, stats, reserve=True)
    directory, tape, L, size = archive
    r = max([1]+[len(row[3]) for row in directory])
    D = prod(row[2] for row in directory)
    radius = (M*n)**(p+2)
    qs = [q for q in bank(n) if D % q][:c(2*radius+1)]
    assert len(qs) == c(2*radius+1)
    rounds = 2+(H+c(M))*(2+p)
    b = c(search(rounds+2*H**2*n))
    B = max(b, c(search((1 << H)+18)))
    a = max(alpha, c(H*n*n+2+256*n*n))
    ram = Ram(c(2+256*n*n), len(tape), size-len(tape))
    data = ram.data
    peak = max((dimensions(B, len(src), len(ids))[0]
                for src, _, _, ids, _ in directory), default=0)
    assert peak <= ram.cap
    top = len(tape)+peak
    if not dirty:
        fill(ram, a, B, stats)
    slack = data[top:]
    stats.update(runs=1, no_primes=not qs)
    stats['peak_words'] = max(stats['peak_words'], size)
    residues = {}
    x, m = 0, 1
    for j, q in enumerate(prime_stream(qs, b, stats), 1):
        engine = Engine(n, q, b, tensor, stats)
        assert q <= 1 << b and engine.B == B
        tags = ram.tags[:ram.base]
        edge = current_edges(graph, archive, old, ram, engine, a)
        assert ram.data is data and len(data) == size+3  # Three trailing canaries in Ram.
        assert ram.high == peak and data[top:] == slack
        assert all(ram.tags[i] is not tag for i, tag in enumerate(tags))

        def leaf(zs):
            return contract(order, A, edge, u, v, [[z] for z in zs], diag, q, r, stats)

        value = (sieve(rows, leaf, q, b, n) if inject else leaf(rows))[0]
        residues[q] = value
        x += m*((value+radius-x)*pow(m, -1, q) % q)
        m *= q
        assert m == prod(qs[-j:]) and 0 <= x < m < 1 << (b*j+1)
        stats.update(openings=1, at_two=q == 2, raw_words=ram.base, empty_prefix=not ram.base,
                     prior_initializations=size, prior_copy_transfers=2*ram.base,
                     prior_fee=2*a+1 + (size+2*ram.base)*(B+a+1) + ram.base*(2*L+1)+L+1)
    assert m > 2*radius
    total = x-radius
    tuples = permutations(order, 2+p) if inject else product(order, repeat=2+p)
    expected, images = 0, set()
    for i, j, *ks in tuples:
        if (diag or i != j) and all(A[i][k]*A[k][j] for k in ks):
            expected += u[i]*v[j]*prod(row[k] for row, k in zip(rows, ks, strict=True))
            if copies:
                images.add(frozenset(tuple(sorted((t, k))) for t in (i, j) for k in ks))
    assert total == expected
    if controller is not None:
        check_run(qs, b, b*rounds+1, radius, expected, residues, controller)
    if copies:
        assert divmod(total, 2*factorial(p)) == (len(images), 0)
    return total


def check_reuse(tensor, compact):
    cursor = Counter()
    for width in range(8):
        for size in range(1 << width):
            ram = Ram(0, size, 0)
            fill(ram, width, 1, cursor)
            assert ram.data[:size] == [0]*size and ram.data[size] == 2**31+size
    print('fill cursor', cursor)
    stats, poison, controller = Counter(), Counter(), Counter()
    for graph, order, rng, mode in stream_cases():
        saved = rng.getstate()
        total = reuse(graph, order, rng, mode, tensor, stats, controller=controller)
        if mode == 'copies' or not order:
            other = Random(0)
            other.setstate(saved)
            assert total == reuse(graph, order, other, mode, tensor, poison, dirty=True)
    assert stats['runs'] == stats['size_reads'] == compact['reservations']
    assert stats['prime_tables'] == stats['runs']
    assert stats['prime_writes'] == stats['prime_reads'] == stats['openings']
    assert stats['prime_tests'] == stats['openings']+stats['runs']
    assert controller['advances'] == stats['openings']
    assert controller['cuts'] == stats['prime_tests']
    assert controller['fee'] == stats['prime_fee']
    assert stats['no_primes'] and not poison['initialized']
    for key in ('openings', 'at_two', 'empty_prefix'):
        assert stats[key] == compact[key]
    assert stats['raw_words'] == compact['packed_words']
    assert stats['prior_initializations'] == compact['initial_words']
    assert stats['prior_copy_transfers'] == compact['copy_transfers']
    print('reused streams', stats)
    print('signed controller', controller)
    print('poison starts', poison['runs'], 'openings', poison['openings'])
    # On the only positive input scale with fewer than three requests,
    # both primes read an empty prefix from the same one-slot array.
    short = Counter()
    assert reuse([[]], (0,), Random(0), 'copies', tensor, short) == 0
    assert short['openings'] == short['empty_prefix'] == 2
    assert short['initialized'] == short['size_reads'] == 1
    assert short['fill_fee'] < short['prior_fee']
    print('two primes', short['fill_fee'], 'previous', short['prior_fee'])


def main():
    check_survey()
    check_copy()
    check_prime_stream()
    stats, tensor, rng = Counter(), coefficients(), Random(18244)
    for q in (2, 3, 7, 101):
        e = Engine(8, q, 7, tensor, stats)
        for d in (1, 2, 4, 8):
            if d <= 2 and q <= 3:
                cases = ([list(a[i:i+d]) for i in range(0, d*d, d)]
                         for a in product(range(q), repeat=d*d))
            else:
                M = [[rng.randrange(q) for _ in range(d)] for _ in range(d)]
                cases = [M, M[:-1]+[M[0]] if d > 1 else [[0]],
                         [[int(i+j == d-1) for i in range(d)] for j in range(d)]]
            for i, A in enumerate(cases):
                check(A, e, i % 2 == 0)
    assert stats['scalar_products'] == stats['crops']+47*stats['tensor_nodes']
    assert stats['crops'] == 18*stats['pivots']
    for n in [*range(257), *(2**j+e for j in range(9, 65) for e in (-1, 0, 1))]:
        H = c(n)
        for alpha in (0, 16, 64):
            width = max(alpha, c(H*n*n+2+256*n*n))
            assert width <= max(alpha, 9+3*H)
            assert H*n*n+1+256*n*n < 1 << width
            # Saturate both independent host bounds, including width one at n = 0.
            assert adc(width, H*n*n, (n*n) << 8, 1) == H*n*n+1+256*n*n
            stats['widths'] += 1
    print('inverse', stats)
    check_reuse(tensor, check_streams(tensor))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
