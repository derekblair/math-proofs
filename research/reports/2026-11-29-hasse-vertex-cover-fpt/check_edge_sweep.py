"""Count the first fifteen exact-width slices with a continuous difference table.

Compile check_edge_sweep.c with -O3 -fPIC -shared -lgmp. One pool process
handles each job. No proposed counts enter the sweep. The sixteenth slice
can start with a short block and is checked separately by check_edge_last.py.
"""
from argparse import ArgumentParser
from collections import Counter
import ctypes as c
from functools import lru_cache
from hashlib import sha256
from multiprocessing import Pool
from pathlib import Path
import sys

from check_edge_certificates import COUNT, STEP, bounds, compare, ordered, read
from check_edge_last import basis, value
from check_edge_packed import BLOCK, check_sources
from check_edge_scalar import differences
from check_edge_tails import field_width
from check_interpolation import at


@lru_cache(maxsize=1)
def load(path):
    sweep = c.CDLL(str(path.resolve())).sweep
    ptr = c.POINTER(c.c_uint64)
    sweep.argtypes = [c.c_uint]*4 + [ptr, ptr]
    sweep.restype = None
    return sweep


def sweep_words(sweep, row, limbs, parts, steps):
    """Store each integer low limb first, without truncating its high bits."""
    if sys.byteorder != "little":
        raise RuntimeError("packed sweep requires little-endian words")
    assert 1 <= len(row) <= 7 and 1 <= limbs <= 65536
    assert 1 <= parts <= 15 and 1 <= steps <= 231
    size = 8*limbs
    data = bytearray().join(x.to_bytes(size, "little") for x in row)
    words = (c.c_uint64*(limbs*len(row))).from_buffer(data)
    counts = (c.c_uint64*parts)()
    sweep(len(row)-1, limbs, parts, steps, words, counts)
    final = [int.from_bytes(data[i:i+size], "little") for i in range(0, len(data), size)]
    return list(counts), final


def table(p, a, width, block):
    kernels = basis(width, block, len(p)-1)
    seeds = [value(p, a+i*block, kernels) for i in range(len(p))]
    return list(differences(seeds))


def count(args):
    path, job = args
    p, first, end = job
    width = field_width(at(p, end))
    stop = first+(COUNT-1)*STEP
    # Even the auxiliary seeds of the last updated row are inside the job.
    assert stop+len(p)*BLOCK <= end+1
    assert STEP % BLOCK == 0 and width*BLOCK % 64 == 0
    for i in range(COUNT-1):
        assert bounds(job, i) == (first+i*STEP, first+(i+1)*STEP)
    row = table(p, first, width, BLOCK)
    counts, final = sweep_words(load(path), row, width*BLOCK//64, COUNT-1, STEP//BLOCK)
    assert final == table(p, stop, width, BLOCK)
    return counts


def check(path, processes):
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_sources()
    rows = ordered()
    weights = Counter(job for row in rows for job in row)
    jobs = sorted(weights, key=lambda j: (field_width(at(j[0], j[2])), len(j[0]), j))
    digest = sha256()
    totals = Counter()
    amounts = {}
    with Pool(processes) as pool:
        scans = pool.imap(count, ((path, job) for job in jobs), chunksize=4)
        for i, (job, parts) in enumerate(zip(jobs, scans, strict=True), 1):
            amounts[job] = parts
            totals[len(job[0])-1] += sum(parts)*weights[job]
            digest.update((repr((job, weights[job], parts))+"\n").encode("ascii"))
            if i % 250 == 0:
                print("Computed", i, "of", len(jobs), flush=True)
    expected = read(rows)
    for job in jobs:
        assert amounts[job] == list(expected[job][:-1]), job
    print("Matched", len(jobs)*(COUNT-1), "slices,", weights.total()*(COUNT-1), "with repeats,",
          len(jobs)*(COUNT-1)*(STEP//BLOCK), "whole blocks")
    print("Weighted totals", dict(sorted(totals.items())), "sum", totals.total())
    print("Sweep SHA-256", digest.hexdigest())
    compare(rows, expected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("--processes", type=int, default=1)
    args = parser.parse_args()
    check(args.library, args.processes)
