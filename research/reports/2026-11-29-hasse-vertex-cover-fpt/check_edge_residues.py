"""Count every low 24-bit contribution without reading a proposed amount.

Build check_edge_residues.c with -O3 -mpopcnt -fPIC -shared, then pass
the library path. This is a numerical check, without a Lean invocation.
"""
from argparse import ArgumentParser
from collections import Counter
import ctypes as c
from hashlib import sha256
from pathlib import Path

from check_edge_bounds import check_amounts, extrema, ranges
from check_edge_certificates import COUNT, bounds, ordered, read
from check_interpolation import at


def load(path):
    lib = c.CDLL(str(path.resolve()))
    u32 = c.POINTER(c.c_uint32)
    lib.prepare.argtypes = []
    lib.prepare.restype = None
    lib.upper_count.argtypes = [c.c_uint, c.c_uint, c.c_uint32]
    lib.upper_count.restype = c.c_uint64
    lib.residues.argtypes = [u32, c.c_uint, u32, c.c_uint, c.POINTER(c.c_uint64)]
    lib.residues.restype = None
    lib.prepare()
    return lib


def low_parts(lib, p, cuts):
    """Return the low byte and two 12-bit popcount sums for each slice.

    For t = a + 4096*j, p(t) equals p(a) + 4096*j*p'(a) modulo
    2^24 by the binomial expansion. The low half is constant. The upper
    half moves around a cycle by adding p'(a) modulo 4096.
    """
    n = len(cuts)-1
    assert 1 <= len(p) <= 7 and 1 <= n <= 65536
    assert 0 <= cuts[0] and cuts[-1] < 2**32
    assert all(a <= b for a, b in zip(cuts, cuts[1:]))
    coeffs = (c.c_uint32*len(p))(*(x % 2**24 for x in p))
    out = (c.c_uint64*(3*n))()
    lib.residues(coeffs, len(p)-1, (c.c_uint32*len(cuts))(*cuts), n, out)
    return list(zip(out[::3], out[1::3], out[2::3], strict=True))


def high_bounds(p, a, b):
    """Apply the interval extrema to 16 subintervals above bit 23."""
    lower = upper = 0
    left = a
    for j in range(1, 17):
        right = a + (b-a)*j//16
        if left < right:
            lo, hi = extrema(at(p, left) >> 24, at(p, right-1) >> 24)
            lower += (right-left)*lo
            upper += (right-left)*hi
        left = right
    return lower, upper


def screen(lib, p, cuts):
    # ranges also checks monotonicity and computes the byte by period 256.
    previous = list(ranges(p, cuts))
    parts = low_parts(lib, p, cuts)
    result = []
    for a, b, (byte, low, high), (old_byte, left, right) in zip(
            cuts[:-1], cuts[1:], parts, previous, strict=True):
        assert byte == old_byte and byte <= low <= byte+4*(b-a)
        assert 0 <= high <= 12*(b-a)
        lo, hi = high_bounds(p, a, b)
        part = (low+high, low+high+lo, low+high+hi)
        assert left <= part[1] <= part[2] <= right
        result.append(part)
    return parts, result


def check(lib):
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    digest = sha256()
    limits = {}
    totals = [0]*6
    for job, copies in sorted(weights.items()):
        p, start, end = job
        cuts = [start]
        for i in range(COUNT):
            a, b = bounds(job, i)
            assert a == cuts[-1]
            cuts.append(b)
        assert cuts[-1] == end+1
        parts, limits[job] = screen(lib, p, cuts)
        for piece, limit in zip(parts, limits[job], strict=True):
            for i, x in enumerate(piece+limit):
                totals[i] += x*copies
        digest.update((repr((job, copies, parts, limits[job]))+"\n").encode("ascii"))
    byte, low, high, exact, minimum, maximum = totals
    assert low+high == exact and exact <= minimum <= maximum
    print("Low byte", byte, "low 12", low, "next 12", high, "low 24", exact)
    print("Positive bounds", minimum, maximum)
    print("Residue rows SHA-256", digest.hexdigest(), flush=True)

    # Only now compare with the published byte and scalar counts, then
    # screen every submitted slice against its own interval.
    assert byte == 2185117876853
    assert minimum <= 37278589560845 <= maximum
    check_amounts(limits, read(rows))
    print("Matched", len(weights)*COUNT, "distinct slice intervals,", weights.total()*COUNT,
          "with multiplicity.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    check(load(parser.parse_args().library))
