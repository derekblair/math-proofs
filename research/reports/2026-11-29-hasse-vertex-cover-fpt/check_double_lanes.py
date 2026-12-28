"""Reconcile slice receipts with the submitted packet and bit addresses.

This is an independent accounting check. It never invokes the C binary
or the route, and contributes no additional positions. Real log lines
are emitted only after the other harness checks a returned slice.
"""
from collections import Counter
from pathlib import Path
import sys

from check_entry import entry_charges
from check_width_packets import packets, read_word


def audit(lines):
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = iter(line for line in lines if not line.startswith("Terms "))
    plan = list(packets(66283, 0))
    count, tail = plan[-1]
    assert len(plan) == 12 and count == 1 and len(tail) == 40
    start = sum(c*sum(n for n, _ in bands) for c, bands in plan[:-1])
    front, _, scale = entry_charges(0)
    base = front + scale
    assert base+start == 582446611078478
    pos, number = start, 0
    pages = vectors = scalar = 0
    counts = Counter()
    for band in range(0, 30, 2):
        (height, word), miss = tail[band:band+2]
        level, loop = divmod(band//2, 5)
        assert word == (199, 39, 199, 39, 7)[loop] and miss == (1, 5)
        assert height == 66283**3 << level
        total = 10 << level
        for i in range(total):
            left = (height+1)*i//total
            right = (height+1)*(i+1)//total
            n = right-left
            fields = ("Slice", number, level, loop, left, right,
                      "local", pos, pos+n, "issued", n)
            assert next(rows, None) == " ".join(map(str, fields)), number
            bits = min(n, height-left)
            assert bits > 0 and n-bits == (i == total-1)
            full, remainder = divmod(bits, 16384)
            vec, tail_bits = divmod(remainder, 256)
            pages += full
            vectors += vec
            scalar += tail_bits
            counts[word] += bits
            counts[5] += n-bits
            assert read_word(plan, pos) == read_word(plan, pos+bits-1) == word
            if n > bits:
                assert read_word(plan, pos+bits) == 5
            pos += n
            number += 1
    assert next(rows, None) is None and number == 350
    assert base+pos == 10774800961130038 and read_word(plan, pos) == 7
    assert sum(counts.values()) == pos-start == 16384*pages+256*vectors+scalar+counts[5]
    assert counts == {5: 15, 7: 7*66283**3, 39: 14*66283**3, 199: 14*66283**3}
    return pages, vectors, scalar, dict(sorted(counts.items()))


if __name__ == "__main__":
    records = (line for filename in sys.argv[1:] for line in Path(filename).read_text().splitlines())
    print("Pages, tail vectors, scalar bits, word counts", audit(records))
