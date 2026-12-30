"""Run with python3 -B. Check one-word relocation and collision control.

The iterative caller has one digit per pending role. It does not build a
collision tree. Compare its complete stream with traversal of a reference
tree, and compare the source bits separately with explicit renaming.
The independent program fixture enumerates endpoint pairs.
"""
from collections import Counter
from math import factorial
from random import Random

from check_archive import c
from check_bias_readback import adc
from check_cut_bank_frames import direct, leaf, minus, nodes, plus, retreat
from check_cut_bank_sink import Sink
from check_cut_build import Tape
from check_cut_link import compile_caller, link
from check_cut_number import Layout
from check_cut_padding import independent, padded
from check_cut_quotient import reference
from check_cut_records import dirty

UP, DOWN = ('up',), ('down',)


def flatten(tree, s):
    op, _, left, *args = tree
    if op == 'leaf':
        yield from left
        return
    yield from flatten(left, s)
    if op == 'plus':
        yield UP
        yield from flatten(args[0], s)
        yield DOWN
        yield 'add', s, s, s+1
    else:
        yield 'const', s+1, -1, None
        yield 'mul', s, s, s+1


def pulse(events, layout, emit, stats, limit):
    """Consume the script without inspecting a tree or any local file size."""
    w, s = layout.k.bit_length(), layout.s
    base = steps = labels = sites = columns = gates = peak = 0

    def name(i):
        nonlocal labels, sites, columns
        labels += 1
        columns += 1
        if i < s:
            sites += 1
            return i
        addr, fee = adc(w, base, i-s)
        assert addr <= layout.k
        columns += fee
        return s+addr

    for event in events:
        if event in (UP, DOWN):
            steps += 1
            if event == UP:
                base, cost = adc(w, base, 0, 1)
            else:
                base, cost = retreat(w, base)
            columns += cost
            assert base is not None and base <= layout.k
            peak = max(peak, base)
        else:
            op, j, x, y = event
            gates += 1
            if op == 'const':
                emit(op, name(j), x, None)
            else:
                emit(op, name(j), name(x), name(y))
    assert base == 0 and steps % 2 == 0 and steps <= 2*gates
    assert gates <= limit and layout.k+1 <= limit
    control = 2*(gates+steps+1)
    reserve = steps*w+labels*(w+1)+control
    b = limit.bit_length()
    common = 2*limit*b+3*limit*(b+1)
    new, old = common+2*(3*limit+1), common+3*limit*b
    assert columns+sites*w+control == reserve <= new
    assert (new < old) == (limit >= 4)
    stats.update(scripts=1, gates=gates, labels=labels, sites=sites, moves=steps,
                 zero_width=w == 0, control=control, measured=columns+control,
                 reserve=reserve, strict=new < old, new=new, old=old)
    stats['peak'] = max(stats['peak'], peak)
    return steps


def shapes(rng, stats):
    def trees(size):
        if size == 0:
            yield leaf(0, [('const', 0, 1, None)])
            return
        for x in trees(size-1):
            yield minus(x)
        for i in range(size):
            for x in trees(i):
                for y in trees(size-1-i):
                    yield plus(x, y)

    def check(tree, n):
        u = Layout(n, 0, tree[1])
        code, _ = direct(tree, u.s)
        limit = max(len(code), u.k+1)
        buf = dirty(rng, (limit+1)*(3+3*c(u.s+limit))+9)
        ref, live = Sink(u, limit, buf), Sink(u, limit, buf)
        ref.drain(code)
        ref.finish()

        def issue(op, j, x, y):
            if op == 'const':
                live.send(op, u.names[j], x)
            else:
                live.send(op, u.names[j], u.names[x], u.names[y])

        steps = pulse(flatten(tree, u.s), u, issue, stats, limit)
        assert steps == 2*nodes(tree)[0]
        live.finish()
        live.same(ref)
        assert live.src.data[live.pos*live.src.b:] == buf[live.pos*live.src.b:]

    for size in range(6):
        for tree in trees(size):
            check(tree, 0)
    for k in sorted({2**b+delta for b in range(9) for delta in (-1, 0, 1)}):
        check(leaf(k, []), 0)
        child = leaf(k, [('const', k+2, -1, None), ('mul', 2, k+2, 1)])
        check(plus(child, minus(child)), 1)
        check(minus(plus(minus(child), child)), 1)


def dispatch(p, s, rng, stats, invoke):
    """Digit j chooses the free branch, j-1 down to 0 are the mergers."""
    w = p.bit_length()
    h = (p*w+p+1).bit_length()
    mem = dirty(rng, p*w+7)
    guard = mem[p*w:]
    j, top, down = p, 0, True
    writes = reads = enters = calls = visits = path_reads = 0

    def put(pos, value):
        nonlocal writes
        assert 0 <= pos <= p*w-w and 0 <= value < 1 << w
        for i in range(w):
            mem[pos+i] = value >> i & 1
        writes += 1

    def get(pos):
        assert 0 <= pos <= p*w-w
        return sum(mem[pos+i] << i for i in range(w))

    while True:
        assert top == (p-j)*w and 0 <= j <= p
        visits += 1
        if down:
            if j:
                enters += 1
                j, _ = retreat(h, j)
                put(top, j)
                top, _ = adc(h, top, w)
            else:
                calls += 1
                pending, done = list(range(p)), []
                for depth in range(p):
                    digit = get(depth*w)
                    path_reads += 1
                    first = pending.pop(0)
                    if digit == len(pending):
                        done.append(first)
                    else:
                        pending[digit] = first, pending[digit]
                assert not pending
                yield from invoke(done)
                down = False
        elif j == p:
            break
        else:
            addr, _ = adc(h, top, (1 << h)-1-w, 1)
            addr %= 1 << h
            digit = get(addr)
            reads += 1
            assert digit <= j
            if digit == j:
                yield UP
                yield 'const', s, 0, None
            else:
                yield DOWN
                yield 'add', s, s, s+1
            nxt, _ = retreat(w, digit)
            if nxt is not None:
                put(addr, nxt)
                yield UP
                down = True
            else:
                yield 'const', s+1, -1, None
                yield 'mul', s, s, s+1
                yield DOWN
                yield 'add', s, s, s+1
                j, _ = adc(h, j, 0, 1)
                top = addr
    internal = 0
    for r in range(1, p+1):
        internal = 1+r*internal
    assert top == 0 and mem[p*w:] == guard
    assert enters == internal and calls == factorial(p)
    assert visits == 2*(internal+calls) and path_reads == p*calls
    assert reads == writes == internal+calls-1
    stats.update(calls=calls, internal=internal, visits=visits, reads=reads, writes=writes,
                 path_reads=path_reads, path_bits=(path_reads+reads+writes)*w)
    stats['digit_space'] = max(stats['digit_space'], p*w)


def oracle(jobs, done, invoke, s):
    if not jobs:
        yield from invoke(done)
        return
    first, *pending = jobs
    yield from oracle(pending, done+[first], invoke, s)
    yield UP
    yield 'const', s, 0, None
    for i in reversed(range(len(pending))):
        yield UP
        merged = pending[:i]+[(first, pending[i])]+pending[i+1:]
        yield from oracle(merged, done, invoke, s)
        yield DOWN
        yield 'add', s, s, s+1
    yield 'const', s+1, -1, None
    yield 'mul', s, s, s+1
    yield DOWN
    yield 'add', s, s, s+1


def control(rng, stats):
    def descriptor(done):
        yield 'call', tuple(done)

    for p in range(9):
        src = dispatch(p, 0, rng, stats, descriptor)
        ref = oracle(list(range(p)), [], descriptor, 0)
        for event, expected in zip(src, ref, strict=True):
            assert event == expected
            stats['tokens'] += 1


def signed(rng, stats):
    for p in (3, 4):
        n = p+2
        raw = [[y for y in range(n) if y != x] for x in range(n)]
        raw[1].remove(0)
        raw[0].extend([1, 1, 2])
        rows = [[1]*n for _ in range(p+2)]
        rows[0] = [0]+[-1]*(n-1)
        rows[1][1] = -1
        ext, anchor = padded(raw, list(range(n)), p, Counter())
        ref = compile_caller(ext, anchor, p, Counter())
        s = (p+2)*n
        src = independent(ext, p)
        last = (1 << c(max(src.dst)+2))-1
        for gate in [(0, last, 1), (2, last, 2*s), (0, 2*s, 1), (2, 2*s, last), (0, 0, -1)]:
            src.put(*gate)
        local = Layout(2*n, p, last-2*s)
        suffix, _ = link(local, src, Counter())

        def expr(group, x):
            if isinstance(group, int):
                return 'leaf', (2+group)*n+x
            return 'mul', expr(group[0], x), expr(group[1], x)

        def invoke(done):
            initial = Tape()
            for i in range(local.size):
                role, x = divmod(i, 2*n)
                if role >= p+2:
                    f = 'const', 0
                elif role >= len(done)+2:
                    f = 'const', int(x == anchor)
                elif x >= n:
                    f = 'const', 0
                elif role < 2:
                    f = 'leaf', n*role+x
                else:
                    f = expr(done[role-2], x)
                initial.emit(f, s+1+i)
            for op, j, x in zip(initial.ops, initial.dst, initial.src, strict=True):
                yield ('const', j, x, None) if not op else ('mul', j, j, x)
            for op, j, x in suffix:
                if op:
                    yield ('add' if op == 1 else 'mul'), s+j, s+j, s+x
                else:
                    yield 'const', s+j, x, None

        out = Tape()

        def issue(op, j, x, y):
            assert op == 'const' or j == x
            out.put({'const': 0, 'add': 1, 'mul': 2}[op], j, x if op == 'const' else y)

        # Exact scratch capacity by the addition and negation recurrences.
        size = 2*local.size+3*2**p
        for j in range(p):
            size = (j+1)*size+2
        u = Layout(n, p, size-1)
        steps = pulse(dispatch(p, s, rng, stats, invoke), u, issue, stats, max(size, len(ref.ops)))
        assert (out.ops, out.dst, out.src) == (ref.ops, ref.dst, ref.src)
        assert steps == 2*sum(factorial(p)//factorial(i) for i in range(p))
        value, grad, pins = reference(raw, rows, Counter())
        inputs = sum(rows, [])
        for q in (3, 17, 101):
            z, adj = out.run(inputs, q)
            assert z == value % q and adj == [g % q for g in grad]
            assert [a*b % q for a, b in zip(adj, inputs, strict=True)] == [x % q for x in pins]
            stats.update(rounds=1, pins=len(pins))
        stats[f'total{p}'] = value


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182541)
    for test in (shapes, control, signed):
        result = Counter()
        test(rng, result)
        print(test.__name__, ' '.join(f'{k}={result[k]}' for k in sorted(result)), flush=True)
