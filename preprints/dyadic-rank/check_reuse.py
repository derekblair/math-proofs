"""Bounded one-tape checks for MomentReuse. Run with python3 -B.

The tape receives every work image in turn, then the signed output. Count
only symbol operations and moves. Logical fees common to the two layouts
cancel in the comparison.
"""
from collections import Counter
from itertools import product
from random import Random

from check_archive import bank, c, recover, search
from check_keys import draw, plan
from check_shores import literal, paths
from check_wire import Tape, decode, encode, execute, instructions, unpack


def admit(original, work, seed, output):
    tape = Tape(original)
    port = max(seed, output)
    request = max(work, port)
    ok = tape.probe(request)
    assert ok == (request <= len(original)) and tape.data == original
    if not ok:
        assert tape.cost == 3*len(original)+1
        return None
    assert tape.cost + 3*min(work, port)+1 == 3*work+3*port+2
    return tape


def prefixes(stats):
    """Vary all three widths independently, including ties and empty fields."""
    for m in range(6):
        for cells in product(b'01', repeat=m):
            original = bytes(cells)
            for F, P, Y in product(range(5), repeat=3):
                single = admit(original, F, P, Y)
                work, io = Tape(original), Tape(original)
                left, right = work.probe(F), io.probe(max(P, Y))
                assert (single is not None) == (left and right)
                if single is None:
                    stats['short_prefixes'] += 1
                    continue
                assert single.sample(P) == io.sample(P)
                for image in (b'1'*F, b'0'*F):
                    single.stamp(image)
                    work.stamp(image)
                    assert single.data == work.data
                    assert single.sample(F) == work.sample(F) == image
                payload = b'10'*(Y//2) + b'1'*(Y % 2)
                single.stamp(payload)
                io.stamp(payload)
                assert single.sample(Y) == io.sample(Y) == payload
                assert single.data == payload + work.data[Y:]
                for j in range(max(F, Y), m+1):
                    assert single.data[j:] == original[j:]
                assert single.cost + 3*min(F, max(P, Y))+1 == work.cost + io.cost
                stats['fit_prefixes'] += 1


def check(raw, order, p, weights, M, rng, stats):
    n, k = len(raw), p+2
    inputs = [x for row in weights for x in row]
    assert len(inputs) == n*k and all(abs(x) <= M for x in inputs)
    total, direct = literal(raw, order, paths(p), [set(order)]*k, weights)
    root = plan(raw, order, Counter())[0]
    code = draw(root, n, k, Counter())[0]
    program = instructions(code, n*k)
    L = len(code)
    slots = n*k+min(L, 3*c(n)+2)+1
    bound = (n*M)**k
    t = (2*bound).bit_length()
    a, b, d = c(slots), c(search(t)), (L+1).bit_length()
    widths = (2, a, a, a, b, b)
    area = (L+1)*sum(widths)
    F = area+2*slots*b+d
    out = bound.bit_length()+1
    P, Y = b*t, n*k*out
    J = max(P, Y)
    capacity = max(F, J)
    dirty = rng.randbytes(capacity+17).translate(bytes(48+(i & 1) for i in range(256)))
    stats.update(programs=1, seed_dominates=P > max(F, Y), output_over_work=Y > F)
    for m in (0, capacity-1, capacity, capacity+17):
        original = dirty[:m]
        tape = admit(original, F, P, Y)
        if tape is None:
            stats['refusals'] += 1
            continue
        # Only the sampled word survives the first write to the work area.
        packed = decode(tape.sample(P))
        primes = bank(t)[:t]
        for q in primes:
            packed = ((packed << b)+q-1) % (1 << P)
        last = original
        residues = []
        for q in reversed(primes):
            packed, digit = divmod(packed, 1 << b)
            assert digit+1 == q
            incoming = tape.sample(area)
            assert incoming == last[:area]
            store = unpack(incoming, widths)
            values, adj = execute(store, program, slots, inputs, q)
            image = bytearray()
            for frame in store:
                for value, width in zip(frame, widths, strict=True):
                    image.extend(encode(value, width))
            for value in values+adj:
                image.extend(encode(value, b))
            image.extend(encode(L+1, d))
            assert len(image) == F
            tape.stamp(image)
            last = image + original[F:]
            assert tape.data == last and len(tape.data) == m
            loaded = tape.sample(F)
            assert unpack(loaded[:area], widths) == store
            files = [x for x, in unpack(loaded[area:-d], (b,))]
            assert files == values+adj and decode(loaded[-d:]) == L+1
            assert files[n*k] == total % q
            row = [files[i]*files[slots+i] % q for i in range(n*k)]
            assert row == [x % q for x in direct]
            residues.append(row)
            stats.update(sweeps=1, residue_entries=len(row))
        assert not packed and tape.data == last
        recovered = [recover(bound, reversed(primes), row)
                     for row in zip(*residues, strict=True)]
        bias = 1 << (out-1)
        payload = b''.join(encode(x+bias, out) for x in recovered)
        tape.stamp(payload)
        answer = [x-bias for x, in unpack(tape.sample(Y), (out,))]
        assert answer == direct and len(answer) == n*k
        assert all(sum(answer[i*n:(i+1)*n]) == total for i in range(k))
        assert tape.data == payload + last[Y:] and len(tape.data) == m
        assert tape.data[max(F, Y):] == original[max(F, Y):]
        credit = 3*min(F, J)+1
        previous = 3*F+3*J+2+3*P+t*(3*area+6*F)+6*Y
        assert tape.cost+credit == previous
        stats.update(admissions=1, entries=len(answer), role_sums=k,
                     negative=sum(x < 0 for x in answer), tape_cost=tape.cost,
                     credit=credit, changed_tail=last[Y:] != original[Y:])


def tests():
    stats, rng = Counter(), Random(84182)
    prefixes(stats)
    jobs = [
        ([], (), 3, 1),
        ([[]], (0,), 3, 1 << 10),
        ([[], []], (1, 0), 0, 3),
        ([[1, 1], [2], []], (0, 1, 2), 1, 3),
        ([[1], [2, 2], [0]], (2, 0, 1), 1, 2),
        ([[1, 2, 1], [3], [3], []], (0, 3, 1, 2), 2, 1),
    ]
    for raw, order, p, M in jobs:
        weights = [[(-M if i == 0 else 1) for _ in order] for i in range(p+2)]
        if len(order) == 3:
            weights[1][0] = 0
            weights[2][-1] = -1
        check(raw, order, p, weights, M, rng, stats)
    assert stats['seed_dominates'] and stats['output_over_work']
    assert stats['changed_tail'] and stats['negative']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('single-tape reuse', dict(tests()))
