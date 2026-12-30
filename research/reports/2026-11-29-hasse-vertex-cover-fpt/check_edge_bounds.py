"""Bound every positive slice before reading any certificate amounts.

Compute the low byte on one period. Bound the remaining bits by the
extreme popcounts on an integer interval. No Lean or controller runs.
"""
from collections import Counter
from itertools import accumulate
import json

from check_edge_certificates import COUNT, bounds, ordered, read
from check_edge_tails import HERE, N, batches
from check_interpolation import at


def extrema(a, b):
    """Exact minimum and maximum popcounts among all integers in [a,b]."""
    assert 0 <= a <= b
    k = (a ^ b).bit_length()
    prefix = (a >> k).bit_count()
    # If k > 0 the interval straddles the change from 011...1 to 100...0
    # below the common prefix. Only 000...0 and 111...1 can improve on them.
    mask = (1 << k)-1
    return prefix + int(a & mask != 0), prefix + k - int(b & mask != mask)


def ranges(p, cuts):
    """Yield (low byte total, minimum total, maximum total) per half-open slice."""
    # All Horner suffixes are positive at the first point. Inductively each
    # stays positive and nondecreasing as the nonnegative argument grows.
    assert cuts[0] >= 0 and p and all(at(p[i:], cuts[0]) > 0 for i in range(len(p)))
    prefix = list(accumulate(((at(p, t) & 255).bit_count() for t in range(256)), initial=0))

    def low(t):
        periods, rest = divmod(t, 256)
        return periods*prefix[-1]+prefix[rest]

    for a, b in zip(cuts, cuts[1:]):
        assert a <= b
        if a == b:
            yield 0, 0, 0
            continue
        bits = low(b)-low(a)
        lower, upper = extrema(at(p, a) >> 8, at(p, b-1) >> 8)
        yield bits, bits+(b-a)*lower, bits+(b-a)*upper


def slice_ranges(job):
    p, start, end = job
    cuts = [start]
    for i in range(COUNT):
        a, b = bounds(job, i)
        assert a == cuts[-1]
        cuts.append(b)
    assert cuts[-1] == end+1
    return list(ranges(p, cuts))


def check_amounts(limits, amounts):
    assert limits.keys() == amounts.keys()
    for job, parts in limits.items():
        for i, ((_, lo, hi), amount) in enumerate(zip(parts, amounts[job], strict=True)):
            assert lo <= amount <= hi, (job, i, lo, amount, hi)


def check():
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    limits = {job: slice_ranges(job) for job in weights}
    byte, minimum, maximum = (sum(weights[job]*amount[i]
                                  for job, parts in limits.items() for amount in parts)
                              for i in range(3))
    pairs, valuations, singles, prefix, charges, fields = map(sum, zip(*batches()))
    assert singles == weights.total()
    assert singles*N-prefix == sum((hi-lo+1)*m for (_, lo, hi), m in weights.items())
    assert 0 < byte <= minimum <= maximum < fields
    # Affine charge plus the cancelling pairs and short exceptional prefixes.
    fixed = 2961841881949 + pairs*322*N - valuations + charges
    assert fixed == 152584961755931
    lo, hi = fixed+minimum, fixed+maximum
    print("Low byte", byte, "positive bounds", minimum, maximum)
    print("Inspection bounds", lo, hi, flush=True)

    saved = json.loads((HERE / "clock-predictions.json").read_text())["one_edge"]
    for n, row in enumerate(saved, 3):
        assert row["n"] == n and int(row["adaptive"]) == int(row["paired"])+11
        for name in ("paired", "adaptive"):
            predicted = int(row[name])
            base = predicted-189863551316776
            d = 0
            while (base+lo)//10**d != (base+hi)//10**d:
                d += 1
            assert (base+lo)//10**d == predicted//10**d
            assert d == {3: 15, 4: 14, 5: 15, 6: 16}[n]
            print(n, name, len(str(predicted))-d, "of", len(str(predicted)), "digits")
    assert len(saved) == 4
    check_amounts(limits, read(rows))
    print("Matched", len(weights)*COUNT, "distinct slice intervals,", weights.total()*COUNT,
          "with multiplicity.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
