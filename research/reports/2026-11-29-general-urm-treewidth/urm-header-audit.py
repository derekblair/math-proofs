"""Turn two unary fields on one input into the slot and endpoint clocks.

The first pass also runs at zero. Only the destination bit controls the next
pass. Reference counts, snapshots and bounds are for assertions. Reuse the
existing turn, fork, slot split, preorder, controller and interpreter checks.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("preorder", Path(__file__).with_name("urm-preorder-audit.py"))
preorder = module_from_spec(spec)
spec.loader.exec_module(preorder)
control, fine, setup = preorder.control, preorder.fine, preorder.setup
slot, tag, fork = setup.direct.slot, setup.direct.tag, setup.fork


def snapshot(head):
    return tuple(head.live), tuple(head.free)


def convert(bits, f, h, u, stats):
    # Derive the oracle from the encoded string. The moving heads do not
    # receive the field length, a parity count or an iteration budget.
    q = bits.index(0)
    v, tail = max(1, q.bit_length()), bits[q+1:]
    size = len(bits)+len(f)
    cap = size+max(len(h), q//2+1, v)+max(len(u), v)
    bill = sum(3*((q >> j)+1)+2*(q >> (j+1))+5 for j in range(v))+2
    a, b, c = preorder.Head(bits, f), preorder.Head(free=h), preorder.Head(free=u)
    high = size+len(h)+len(u)
    work = reads = writes = reused = passes = peeks = 0

    def check():
        nonlocal high
        now = a.cells()+b.cells()+c.cells()
        assert a.cells() == size and high <= now <= cap
        assert work == 3*reads+2*writes+peeks <= bill
        high = now

    def push(dst, x):
        nonlocal writes, reused, work
        if dst.free:
            dst.free.popleft()
            reused += 1
        dst.live.appendleft(x)
        writes += 1
        work += 2
        check()

    src, dst = a, b
    while True:
        n = q >> passes
        left, right = snapshot(src), snapshot(dst)
        field, quotient = tuple(tag(n)), tuple(tag(n//2))
        assert left[0][:n+1] == field
        before = work
        push(dst, 0)
        odd = 0
        while True:
            x = src.live.popleft()
            src.free.appendleft(x)
            reads += 1
            work += 3
            check()
            if not x:
                break
            odd ^= 1
            if not odd:
                push(dst, 1)
        push(c, odd)
        peeks += 1
        work += 1
        check()
        passes += 1
        assert odd == n % 2 and work-before == 3*(n+1)+2*(n//2)+5
        assert snapshot(src) == (left[0][n+1:], field[::-1]+left[1])
        assert snapshot(dst) == (quotient+right[0], right[1][len(quotient):])
        assert b.cells() == max(len(h), q//2+1) and c.cells() == max(len(u), passes)
        if not dst.live[0]:
            stop = dst.live.popleft()
            dst.free.appendleft(stop)
            work += 2
            assert stop == 0 and work == bill
            break
        src, dst = dst, src

    digits = tuple(map(int, bin(q)[2:]))
    assert passes == v and snapshot(c) == (digits, tuple(u[v:]))
    assert bytes(a.live) == tail and len(a.free) == q+1+len(f) and not b.live
    assert high == a.cells()+b.cells()+c.cells() <= cap
    # Keep physical identities: the binary output always goes on b.
    spare = tuple(b.free)
    init = fork.BLANK, snapshot(b), fork.BLANK, snapshot(c)
    out, steps, turn, gates = fork.run("copy", init, cap-size, set(), turn=True)
    word = out[1]
    assert word == (digits[::-1], spare[v:]) and out[3] == ((), digits[::-1]+tuple(u[v:]))
    assert (steps, turn, gates) == (2*v+1, 5*v+1, 0)
    assert size+sum(map(fork.cells, out)) == cap
    assert work+turn+5*sum(word[0]) == 8*q+13*v+3
    assert work+turn <= 21*q+16
    start = word, fork.BLANK, fork.BLANK, fork.BLANK
    clock_space = fork.cells(word)+3*v
    out, steps, fee, gates = fork.run("one", start, clock_space, set())
    assert out[0] == word and out[1] == ((1,)*v, ())
    assert (steps, fee, gates) == (8*v+3, 18*v+3, 0)
    assert sum(map(fork.cells, out)) == clock_space
    stats.update(cases=1, zero=not q, dirty=bool(f or h or u), passes=passes,
                 swaps=passes-1, reads=reads, writes=writes, reused=reused, pops=1,
                 loop=work, turn=turn, conversion=work+turn, clock=fee,
                 stale_word=bool(word[1]), input_last=dst is a)
    stats["peak"] = max(stats["peak"], cap)
    return snapshot(a), out[1][0], cap, clock_space


def synthetic():
    stats, splits = Counter(), Counter()

    def test(q, t, xs, f, h, u):
        bits = tag(q)+tag(t)+xs
        source, clock, _, _ = convert(bits, f, h, u, stats)
        rest, param, left, right = slot.split(*source, splits)
        assert rest == xs and bytes(param.live) == tag(t)
        assert left == right == [1]*(t+1) and clock == (1,)*max(1, q.bit_length())

    for q, t, xs, f, h, u in product(range(17), range(3), fork.words(2),
                                      fork.STALE, fork.STALE, fork.STALE):
        test(q, t, bytes(xs), f, h, u)
    for k, delta in product(range(5, 13), (-1, 0, 1)):
        q = (1 << k)+delta
        for holes, parity in product((0, q//2, q//2+1, q//2+2), (k-1, k, k+2)):
            test(q, k, b"\1\0\1", (0, 1), (1,)*holes, (0,)*parity)
    assert stats["cases"] == splits["splits"] == 17*3*7*4**3+8*3*4*3
    print("Three-head conversion", stats, "slot split", splits)


def replay(sessions):
    delivery = control.through.delivery
    producer = delivery.producer if sessions else setup.direct.prod
    allocator = delivery.allocation if sessions else slot.allocation
    radix = producer.link.radix
    normalize, split, head, read = radix.normalize, slot.split, slot.head, producer.read
    stats, totals, steps = Counter(), Counter(), Counter()
    inputs, prepared, ready = [], [], []

    def fixture(q, *args):
        # Only the fixture encoder needs q before the first split.
        assert not inputs
        inputs.append(tag(q))
        return normalize(q, *args)

    def header(bits, stale, counts):
        src, clock, cap, clock_space = convert(inputs.pop()+bits, stale, (), (), stats)
        heads = []

        def capture(*args):
            heads.append(head(*args))
            return heads[-1]

        with patch.object(slot, "head", capture):
            result = split(*src, counts)
        live, free = slot.snapshot(heads[0])
        assert bytes(live) == result[0] and len(heads) == 4
        split_room = sum(sum(map(len, slot.snapshot(h))) for h in heads)
        assert split_room == len(live)+len(free)+3*len(result[1].live)
        assert len(free) == len(bits)-len(live)+len(src[1])
        assert not prepared
        prepared.append((bytes(free), clock, cap, clock_space, split_room))
        return result

    def translate(bits, d, b, depth):
        free, clock, cap, clock_space, split_room = prepared.pop()
        assert d == len(clock)
        out, tail, ref, run = preorder.compare(bits, d, b, depth, totals, f=free)
        old = sum(ref[k] for k in ("inputs", "gates", "tag probes", "outputs"))
        totals["allocation"] += old
        registers = 3*b*(d+1)+2*b+2*d
        reserve = cap+clock_space+split_room+run.peak+registers
        stats["sum"] = max(stats["sum"], reserve)
        # Here the parity and quotient heads both start blank. Keep the
        # parity tape, all clock tapes and the three split outputs.
        retained = run.peak+3*b+d+clock_space
        assert cap+3*d == len(bits)+len(free)+d+clock_space
        assert cap+3*d+3*b == split_room+d+clock_space <= retained
        assert retained+registers <= reserve
        files = (run.nodes+1)*b*(d+1)+registers
        assert retained+registers <= len(bits)+len(free)+3*b+d+clock_space+2*old+files
        stats["retained"] = max(stats["retained"], retained)
        stats["with_registers"] = max(stats["with_registers"], retained+registers)
        assert not ready
        ready.append((bytes(run.src.live), clock, len(free)))
        return out, tail, ref

    def reader(bits, q, b, d, s, depth):
        tape, clock, n = ready[-1]
        assert tape == bits and d == len(clock) and n == 2+q+1+b
        return read(tape, q, b, d, s, depth)

    def dispatch(bits, d, counts):
        tape, clock, _ = ready.pop()
        assert tape == bits
        actual = fine.fine(tape, d, steps, clock=clock)
        for event, expected in zip(actual, fine.grouped(bits, d, counts), strict=True):
            assert event == expected
            yield event

    with patch.object(radix, "normalize", fixture), patch.object(slot, "split", header), \
            patch.object(allocator, "translate", translate), patch.object(producer, "read", reader), \
            patch.object(control, "dispatch", dispatch):
        control.replay(sessions)
    assert not inputs and not prepared and not ready
    assert totals["trees"] == steps["cases"] == stats["cases"] == (9 if sessions else 13)
    assert totals["outline"] == steps["consumed"]
    assert totals["allocation"] == (3862 if sessions else 9522)
    assert totals["work"] == (10301 if sessions else 22316)
    assert steps["work"] == (5249 if sessions else 9960)
    stats["setup"] = stats["conversion"]+stats["clock"]+totals["work"]
    print("Named walks" if sessions else "Direct fixtures", stats, "preorder", totals, "controller", steps)


if __name__ == "__main__":
    synthetic()
    replay(False)
    replay(True)
