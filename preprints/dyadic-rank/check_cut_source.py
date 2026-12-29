"""Check the compact instruction bank against direct staging and dual sweeps.

Run with python3 -B and assertions. The source uses supplied register numbers.
The price comparison pays for a fresh write on every replay, even when one
source image is used at several primes to test modulus independence.
"""
from collections import Counter
from itertools import product
from random import Random

from check_cut_file import File, port, stage
from check_cut_records import STOP, Slice, dirty, lower, rise, tangent
from check_cut_synth import compile_pairs


def encode(a, gate):
    op, j, x, y = gate
    if op == "const":
        tag = {0: 0, 1: 1, -1: 2}[x]
        x = y = j
    else:
        tag = {"add": 3, "mul": 4}[op]
    assert max(j, x, y) < 1 << a
    return (((tag << a | j) << a | x) << a) | y


def save(src, a, code):
    pos, before = 0, src.data[:]
    h = src.size.bit_length()
    for gate in code:
        src.put(pos, encode(a, gate))
        pos = (pos+1) % (1 << h)
    src.put(pos, 5 << (3*a))
    assert (pos+1) % (1 << h) == src.size
    assert src.data[:src.offset] == before[:src.offset]
    assert src.data[src.end:] == before[src.end:]
    return src.price()+src.size*(h+(h+src.b+1)+3+h+2)


def scan(src, dst, q):
    """No reference to the code or its arguments in this pass."""
    a, n, h = dst.a, dst.n, dst.h
    assert src.size == n and src.b == 3+3*a
    pos, before, opening = 0, src.price(), dst.b+2
    for _ in range(n):
        z = src.read(pos)
        z, y = divmod(z, 1 << a)
        z, x = divmod(z, 1 << a)
        tag, j = divmod(z, 1 << a)
        opening += dst.frame
        if tag >= 5:
            assert tag == 5 and j == x == y == 0
            dst.io(pos, STOP)
            break
        v = (0, j, x, y, (0, 1, q-1)[tag], 0) if tag < 3 else (tag-2, j, x, y, 0, 0)
        dst.io(pos, v)
        pos = (pos+1) % (1 << h)
        opening += h+2
    else:
        raise AssertionError("missing stop")
    assert pos+1 == n
    return opening+dst.price(), src.price()-before+n*(h+(h+src.b+1)+3)


def exercise(code, size, primes, rng, stats, storage):
    n, a = len(code)+1, max(0, size-1).bit_length()
    w, h = 3+3*a, n.bit_length()
    end = 1 << (n*w).bit_length()
    if len(storage) < end+13:
        storage.extend(dirty(rng, end+13-len(storage)))
    src = File(storage, end-n*w, end.bit_length(), n, w)
    written = save(src, a, code)
    saved = storage[:]
    U = h+port(src.A, n, w)+(h+w+1)+3
    assert written == n*(U+h+2)
    stats.update(images=1, empty=not code, zero_address=a == 0, words=n,
                 reused_fee=written, saved_writes=(len(primes)-1)*written)
    for q in primes:
        b, offset = (q-1).bit_length(), rng.randrange(20)
        top = offset+n*(2+3*a+2*b)
        data = dirty(rng, top+9)
        dst = Slice(data, offset, top.bit_length(), n, a, b)
        ref = Slice(data[:], offset, top.bit_length(), n, a, b)
        stage_stats = Counter()
        stage(ref, q, code, stage_stats)
        opening, read = scan(src, dst, q)
        assert read == n*U and written+read == n*(2*U+h+2)
        assert opening == stage_stats['stage_cost'] and dst.data == ref.data
        assert storage == saved
        if size:
            x = [rng.randrange(q) for _ in range(size)]
            out = rng.randrange(size)
            values, adj = x[:], [int(j == out) for j in range(size)]
            pos, _ = rise(dst, q, values, 0, n)
            lower(dst, q, adj, pos, n+1)
            assert pos+1 == n and (values, adj) == tangent(code, q, x, out)
            stats['dual_sweeps'] += 1
        stats.update(replays=1, read_bits=n*w, source_fee=written+read, reused_fee=read)
    assert stats['reused_fee']+stats['saved_writes'] == stats['source_fee']


def main():
    rng = Random(95182)
    storage, stats = bytearray(), Counter()
    for size in range(4):
        ids = range(size)
        alphabet = [('const', i, z, None) for i in ids for z in (-1, 0, 1)]
        alphabet.extend((op, *coords) for op in ('add', 'mul')
                        for coords in product(ids, repeat=3))
        for length in range(3):
            for code in product(alphabet, repeat=length):
                exercise(code, size, (2, 3, 17), rng, stats, storage)
    print("All tapes with up to three registers and two gates", dict(stats))
    stats.clear()
    raw = [[y for y in range(5) if x != y] for x in range(5)]
    code, k, _ = compile_pairs(raw, 3)
    exercise(code, 25+k+1, (2, 3, 5, 17, 257), rng, stats, storage)
    exercise([], 1, (2, 5), rng, stats, storage)
    print("Walk tape then empty tape on the same source bank", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
