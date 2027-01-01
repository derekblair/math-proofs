"""Check the packed initializer on every one-edge slice without counting bits.

Project each seed and each slice modulo q-1 and q+1 at its actual field
radix q. The first projection sees the sum of the fields, the second
sees their alternating sum. The independent side uses power sums at
stride two. Congruences do not determine popcounts or check Lean proofs.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
import re

from check_clock_lean import DRIVER
from check_edge_certificates import COUNT, STEP, bounds, compare, ordered, read
from check_edge_scalar import differences
from check_edge_tails import END, HERE, field_width
from check_interpolation import at

BLOCK = 16384


def definition(module, name, form):
    """Match one complete definition after removing comments and strings."""
    text = DRIVER["source"](HERE / f"Hasse{module}.lean")
    matches = re.findall(rf"^(?:private )?def {re.escape(name)}(?=\s)(.*?)(?=^\S|\Z)",
                         text, re.M | re.S)
    assert [" ".join(body.split()) for body in matches] == [form], (module, name, matches)


def check_sources():
    """Pin the recurrence, slice parameters and the separate batch 252 implementation."""
    assert (COUNT, STEP, END, BLOCK) == (16, 3784704, 60555268, 16384)
    definition("Differences", "difference", ": ℕ → (ℕ → ℤ) → ℕ → ℤ | 0, f => f "
               "| j+1, f => difference j (fun a => f (a+1) - f a)")
    definition("EdgePolynomials", "value", "(z : ℤ) : Coeffs → ℤ | [] => 0 "
               "| a :: p => a + z * value z p")
    definition("GridGeometric", "geometric", "(w B : ℕ) : ℕ → (ℕ → ℤ) → ℤ | 0, _ => 0 "
               "| k+1, f => let q := (2 : ℤ)^w let top : ℤ := ((1 : ℕ) <<< (w*B) : ℕ) "
               "(top * f B - f 0 - q * geometric w B k (fun i => f (i+1) - f i)) / (q-1)")
    definition("EdgePositive", "probe", ": ℕ → ℕ → ℕ → ℕ | 0, _, a => a+1 "
               "| k+1, n, a => let mid := a + 2^k probe k n (if n < 2^mid then a else mid)")
    definition("EdgePositive", "Job.width", "(j : Job) := probe 8 (Pivot.value 60555268 j.coeffs).toNat 0")
    definition("EdgeSingleCosts", "Job.size", "(j : Job) := 60555269 - j.first")
    definition("EdgeSlices", "Job.seed", "(j : Job) (s B k : ℕ) : ℤ := "
               "difference k (fun a => geometric j.width B (j.coeffs.length-1+1) "
               "(fun i => Pivot.value (((j.first+s : ℕ) : ℤ) + B*(a : ℤ) + i) j.coeffs)) 0")
    definition("EdgeSlices", "Job.segment", "(j : Job) (s B n : ℕ) := "
               "ParallelBits.run j.width B (j.coeffs.length-1) n (j.seed s B)")
    definition("EdgeSlices", "Job.interval", "(j : Job) (s n B : ℕ) := let r := n % B "
               "j.segment s r 1 + j.segment (s+r) B (n/B)")
    definition("EdgeSlices", "Job.cut", "(j : Job) (i : ℕ) := "
               "if i < 16 then min (3784704*i) j.size else j.size")
    definition("EdgeSlices", "Job.slice", "(j : Job) (i : ℕ) := "
               "j.interval (j.cut i) (j.cut (i+1) - j.cut i) 16384")
    definition("GridBitLoop", "run", "(w B d n : ℕ) (r : ℕ → ℤ) := "
               "loop ((w*B+31)/32) n (window r 0 (d+1)) 0")
    definition("GridBitLoop", "window", "(r : ℕ → ℤ) (a : ℕ) : ℕ → List ℤ "
               "| 0 => [] | n+1 => r a :: window r (a+1) n")
    definition("GridBitLoop", "update", ": List ℤ → List ℤ "
               "| [] => [] | x :: xs => (x + xs.headD 0) :: update xs")
    definition("GridBitLoop", "loop", "(words : ℕ) : ℕ → List ℤ → ℕ → ℕ "
               "| 0, _, acc => acc | n+1, row, acc => "
               "loop words n (update row) (acc + count words (row.headD 0).toNat)")
    definition("EdgeBlock252", "segment", "(s B n : ℕ) := ParallelBits.run 213 B 6 n "
               "(fun k => difference k (fun a => geometric 213 B 7 (fun i => "
               "Pivot.value (((2+s : ℕ) : ℤ) + B*(a : ℤ) + i) coefficients)) 0)")
    definition("EdgeBlock252", "cut", "(i : ℕ) := if i < 16 then min (3784704*i) 60555267 else 60555267")
    definition("EdgeBlock252", "slice", "(i : ℕ) := let n := cut (i+1) - cut i let r := n % 16384 "
               "segment (cut i) r 1 + segment (cut i+r) 16384 (n/16384)")


@lru_cache(maxsize=4096)
def top(q, length, steps):
    # The full shift q^length differs by a multiple of this modulus.
    # Each exact division can consume one factor of q-1.
    return pow(q, length, (q*q-1)*(q-1)**steps)


def geometric(left, right, q, length):
    """Signed endpoint recurrence on two columns of scalar differences."""
    weight = top(q, length, len(left))
    value = 0
    for a, b in zip(reversed(left), reversed(right), strict=True):
        value, rest = divmod(weight*b - a - q*value, q-1)
        assert not rest
    return value % (q*q-1)


def stride_sum(p, a, n):
    """Sum p(a+2i) over i < n by telescoping consecutive powers."""
    sums = []
    for k in range(1, len(p)+1):
        delta = (a+2*n)**k - a**k
        for j, total in enumerate(sums):
            delta -= comb(k, j)*2**(k-j)*total
        value, rest = divmod(delta, 2*k)
        assert not rest
        sums.append(value)
    return sum(c*s for c, s in zip(p, sums, strict=True))


def match(value, p, a, length, q):
    even = stride_sum(p, a, (length+1)//2)
    odd = stride_sum(p, a+1, length//2)
    assert (value-even-odd) % (q-1) == 0, ("sum", p, a, length)
    assert (value-even+odd) % (q+1) == 0, ("alternating", p, a, length)


def segment(p, a, block, n, q):
    """Check each seed value, then sum the row heads before all updates."""
    assert block > 0 and n > 0 and (n == 1 or block % 2 == 0)

    def column(t):
        return list(differences([at(p, t+i) for i in range(len(p))]))

    left = column(a)
    seeds = []
    for j in range(len(p)):
        t = a+j*block
        right = column(t+block)
        # The initial differences can use points beyond the last counted block.
        x = geometric(left, right, q, block)
        match(x, p, t, block, q)
        seeds.append(x)
        left = right

    # The kth forward difference contributes C(i,k) at block i.
    # All whole blocks have even length, preserving the alternating sign.
    value = sum(comb(n, k+1)*x for k, x in enumerate(differences(seeds))) % (q*q-1)
    match(value, p, a, n*block, q)
    return value


def interval(p, a, stop, q, block=BLOCK):
    """Place the short block first, including its parity in the second projection."""
    assert stop >= a and block > 0 and block % 2 == 0 and q > 1
    n, r = divmod(stop-a, block)
    prefix = segment(p, a, r, 1, q) if r else 0
    whole = segment(p, a+r, block, n, q) if n else 0
    value = (prefix + (q if r % 2 else 1)*whole) % (q*q-1)
    match(value, p, a, stop-a, q)
    return value


def slices(job):
    p, first, last = job
    width = field_width(at(p, last))
    q = 1 << width
    assert first >= 2 and all(at(p[i:], first) > 0 for i in range(len(p)))
    size = last+1-first
    cuts = [first+min(i*STEP, size) for i in range(COUNT)] + [last+1]
    for i, (a, b) in enumerate(zip(cuts, cuts[1:])):
        assert (a, b) == bounds(job, i) and first <= a < b <= last+1
        value = interval(p, a, b, q)
        yield a, b, width, value % (q-1), value % (q+1)


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_sources()
    rows = ordered()
    (p, first, last), = rows[252]
    assert (len(p), first, last, at(p, last).bit_length()) == (7, 2, END, 213)
    weights = Counter(job for row in rows for job in row)
    digest = sha256()
    seeds = short = odd = blocks = count = 0
    for job in sorted(weights):
        for row in slices(job):
            a, b, *_ = row
            n, r = divmod(b-a, BLOCK)
            count += 1
            short += bool(r)
            odd += r % 2
            blocks += n
            seeds += len(job[0])*(bool(n)+bool(r))
            digest.update((repr((job, weights[job], row))+"\n").encode("ascii"))
    assert count == len(weights)*COUNT
    print("Distinct jobs", len(weights), "slices", count, "weighted slices", weights.total()*COUNT)
    print("Projected seed values", seeds, "whole blocks", blocks, "short blocks", short, "odd", odd)
    print("Slice projections SHA-256", digest.hexdigest())
    # Compare the generated inputs only after the projections have been computed.
    compare(rows, read(rows))


if __name__ == "__main__":
    check()
