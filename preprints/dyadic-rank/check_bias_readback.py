"""Check the short final CRT adder and addressed readback with python3 -B.

The two inputs of the model are a list of target integers within the
radius and a dirty output slice. The model builds synthetic residue
streams. It does not construct graph programs or execute their gates.
"""
from collections import Counter
from functools import cache
from math import prod
from random import Random


def adc(width, x, y, carry=0):
    """Ripple low digits first, including the final carry."""
    assert x >> width == y >> width == 0 and carry in (0, 1)
    word = cells = 0
    for j in range(width):
        total = (x >> j & 1) + (y >> j & 1) + carry
        word |= (total & 1) << j
        carry = total >> 1
        cells += 1
    return word | (carry << width), cells


def invert(radius):
    mask = cells = 0
    while radius:
        mask |= (1 - (radius & 1)) << cells
        radius >>= 1
        cells += 1
    return mask, cells


def divide(index, n, digits):
    assert n > 0 and index < 1 << digits
    width = n.bit_length() + 1
    base = 1 << width
    quotient = remainder = cells = 0
    for j in reversed(range(digits)):
        r = 2 * remainder + (index >> j & 1)
        word, cost = adc(width, r, base - n)
        cells += cost
        quotient *= 2
        if word >= base:
            quotient += 1
            remainder = word - base
        else:
            remainder = r
    return quotient, remainder, cells


def locate(index, n, p):
    row, vertex, cells = divide(index, n, ((2 + p) * n).bit_length())
    width = (2 + p).bit_length()
    word, cost = adc(width, row, (1 << width) - 3, 1)
    if word >> width:
        role = ("middle", word % (1 << width))
        assert role[1] < p
    else:
        role = ("end", row & 1)
    assert vertex < n
    return (role, vertex), cells + cost


def flatten(key, n, p):
    (kind, i), vertex = key
    b, r = (2 + p).bit_length(), ((2 + p) * n).bit_length()
    row, columns = adc(b, 2 if kind == "middle" else 0, i)
    base = 0
    for j in reversed(range(b)):
        base, fee = adc(r, base, base)
        columns += fee
        base, fee = adc(r, base, n if row >> j & 1 else 0)
        columns += fee
    index, fee = adc(r, vertex, base)
    assert columns + fee == b + 2 * r * b + r
    return index, columns + fee


def seek(offset, index, width, r, A):
    pos = columns = 0
    for j in reversed(range(r)):
        pos, fee = adc(A, pos, pos)
        columns += fee
        pos, fee = adc(A, pos, width if index >> j & 1 else 0)
        columns += fee
    pos, fee = adc(A, pos, offset)
    assert pos == offset + index * width
    return pos, columns + fee


@cache
def primes(radius):
    """First t odd primes under the bound used by the direct screen."""
    t = (2 * radius).bit_length()
    limit = 8 * (t + 2) * ((t + 1).bit_length() + 1)
    b = (limit - 1).bit_length()
    qs = []
    for q in range(3, limit + 1, 2):
        if len(qs) == t:
            break
        if all(q % d for d in qs if d * d <= q):
            qs.append(q)
    k = b * t + 1
    assert len(qs) == t and 2 * radius < prod(qs) < 1 << k
    return tuple(reversed(qs)), k


def reconstruct(stream, qs, radius):
    """Consume the residues in pop order, keeping the bias B."""
    modulus, x = 1, 0
    for q, value in zip(qs, stream, strict=True):
        d = ((value + radius - x) * pow(modulus, -1, q)) % q
        x += d * modulus
        modulus *= q
        assert x < modulus
    return x


def boundary_checks(rng, stats):
    for radius in range(256):
        mask, h = invert(radius)
        assert mask + radius + 1 == 1 << h
        for z in range(-radius, radius + 1):
            word, columns = adc(h + 1, z + radius, mask, 1)
            assert columns == h + 1 and word == z + (1 << h)
            stats["exhaustive_words"] += 1
    for exponent in (8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256):
        for delta in (-1, 0, 1):
            radius = (1 << exponent) + delta
            mask, h = invert(radius)
            qs, k = primes(radius)
            values = [-radius, 0, radius]
            values.extend(rng.randint(-radius, radius) for _ in range(5))
            for z in values:
                x = reconstruct((z % q for q in qs), qs, radius)
                word, width = adc(h + 1, x, mask, 1)
                assert word == z + (1 << h) and width <= k
                stats["wide_words"] += 1


def profile(n, p, radius, offset, rng, stats):
    mask, h = invert(radius)
    qs, k = primes(radius)
    s, w = (2 + p) * n, h + 1
    end = offset + s * w
    A, r = end.bit_length(), s.bit_length()
    roles = [("end", 0), ("end", 1)] + [("middle", i) for i in range(p)]
    order = [(role, vertex) for role in roles for vertex in range(n)]
    targets = {key: rng.randint(-radius, radius) for key in order}
    for key, z in zip(order, (-radius, radius, 0)):
        targets[key] = z
    slots = {}
    for key, z in targets.items():
        slots[key] = reconstruct((z % q for q in qs), qs, radius)
    data = bytearray(rng.randrange(2) for _ in range(end + 23))
    before = data[:]
    addresses = indices = probes = transfers = decoders = 0
    for index in range(s):
        key, fee = locate(index, n, p)
        assert key == order[index]
        indices += fee
        transfers += r + w + 1
        x = slots[key]
        word, fee = adc(w, x, mask, 1)
        decoders += fee
        assert word < 1 << w
        pos, fee = seek(offset, index, w, r, A)
        addresses += fee
        for j in range(w):
            data[pos] = word >> j & 1
            pos, fee = adc(A, pos, 1)
            addresses += fee
            probes += 1
    assert data[:offset] == before[:offset] and data[end:] == before[end:]
    queries = order[:]
    rng.shuffle(queries)
    reads = 0
    for key in queries:
        i, labels = flatten(key, n, p)
        assert order[i] == key
        pos, columns = seek(offset, i, w, r, A)
        word = 0
        for j in range(w):
            word |= data[pos] << j
            pos, fee = adc(A, pos, 1)
            columns += fee
        assert word - (1 << h) == targets[key]
        reads += labels + columns + w * (A + 2)
    b = (2 + p).bit_length()
    assert reads == s * (b + 2 * r * b + r + 2 * A * r + A + w * A + w * (A + 2))
    assert w <= k
    saved = s * (k - w)
    Z = w * (A + 2) + 2 * A * r + A + w * A + r + w + 1
    J = r * (n.bit_length() + 1) + (2 + p).bit_length()
    charge = h + decoders + probes * (A + 2) + addresses + indices + transfers
    assert indices == s * J and charge + saved == h + s * (k + Z + J)
    stats.update(profiles=1, empty_profiles=s == 0, sites=s, index_columns=indices,
                 probes=probes, complement_bits=h, decoder_columns=decoders,
                 unused_columns=saved, charge=charge, read_charge=reads)


def main():
    rng = Random(94182)
    stats = Counter()
    boundary_checks(rng, stats)
    for n in range(18):
        for p in range(12):
            for radius, offset in ((0, 0), ((2 * n) ** (2 + p), 13)):
                profile(n, p, radius, offset, rng, stats)
    print("Signed CRT and packed output", dict(stats))


if __name__ == "__main__":
    main()
