"""Exact charges predicted for Det.detFlow and Minor.check.

W is Layout.width, so each signed word has W+1 bits. The determinant
uses all n^n tuples, but only permutations contribute arithmetic. Its
time depends on n and W alone. The subsequent zero test also depends
on the population count of the result, including sign extension.
"""
from functools import lru_cache
from itertools import product
from math import comb, factorial

import check_flow as flow
from check_lagrange import cost, reader


def popcount(W, det):
    """Count ones after reduction mod 2^(W+1), without allocating huge words."""
    w = W+1
    assert w > 0
    bits = ~det if det < 0 else det
    if bits.bit_length() > w:
        bits &= (1 << w)-1
    return w-bits.bit_count() if det < 0 else bits.bit_count()


def pair_ticks(n, W, signs):
    """Total of the ordered filters or sign corrections in one determinant.

    In pairs, each digit x costs 7x+14 including its scan's two exits,
    transfer back and loop tests. Each (later x, earlier y) costs 7y+14
    plus the comparison and oracle charges and one tick per violation.
    Count the extra drain tick per violation here too. For signFlow add
    a negation with two times-loop ticks for every inversion.
    """
    count = factorial(n) if signs else n**n
    # pairs exits, then either times and dropAll exits or test and dropAll.
    fixed = 2 + (3 if signs else 2)
    total = count*(fixed + sum(7*x+14 for x in range(n)))
    if n == 1:
        return total
    # Multiplicity of a particular digit pair at any two fixed positions.
    repeats = factorial(n-2) if signs else n**(n-2)
    pairs = 0
    for x, y in product(range(n), repeat=2):
        if signs and x == y:
            continue
        compare = 3*min(x, y)+3
        oracle = compare if signs else 1
        pairs += 7*y+14 + compare + oracle
        if signs:
            pairs += (x < y)*(2 + (6*W+12) + 2)
        else:
            pairs += (x == y)*2
    return total + comb(n, 2)*repeats*pairs


@lru_cache(None)
def det_ticks(n, W):
    """Count detFlow including the wrapped decrement and final drains."""
    assert n > 0 and W >= 0
    w = W+1
    copy = 2*n+2
    start = copy + n*(2*(n-1)+4)+1
    setup = (3*w+2) + copy + 1 + start
    # Each additional leading zero causes a borrow and a refill. One
    # wrap sets F, and the sweep has one extra final loop test.
    zeros = sum(n**i for i in range(n))
    control = 4*n**n + (2*n+4)*zeros + 2
    # For a permutation each digit occurs once. Since record reads
    # are affine in i*n+d, the identity gives the common product time.
    multiply = cost("mulCost", w)
    factors = sum(2*(2*i+3) + (2*i*n+2) + 2*(2*w+2)
                  + cost("Records.readCost", i*n+i, w) + multiply + copy
                  for i in range(n))
    restore = sum(2*i+4 for i in range(n))+1
    diagonal = factors + n+1 + restore + (n*n+1)
    terms = factorial(n)*((3*W+7) + diagonal + (8*W+16))
    return (setup + control + pair_ticks(n, W, False) + terms
            + pair_ticks(n, W, True) + (n*n+1) + n)


def tuple_sum(n, W):
    """Expand the Lean charges by digit, independently of multiplicities."""
    def restore(xs):
        return sum(2*y+4 for y in reversed(xs)) + 1

    def pairs(xs, signs):
        ticks, violations = 1 + restore(xs), 0
        for i, x in enumerate(xs):
            prefix = xs[:i][::-1]
            ticks += 5*x+7 + 1 + restore(prefix) + 1
            for y in prefix:
                oracle = 3*min(x, y)+3 if signs else 1
                bad = (x == y) + (signs and x < y)
                violations += bad
                ticks += 5*y + 3*min(x, y) + oracle + 12 + bad + 1
        return ticks, violations

    def term(xs):
        w = W+1
        diagonal = 1 + restore(xs) + (n*n+1)
        for i, d in enumerate(xs):
            diagonal += (2*d+3 + (2*i*n+2) + (2*w+2) + cost("Records.readCost", i*n+d, w)
                         + cost("mulCost", w) + (2*w+2) + (2*n+2) + (2*d+3) + 1)
        scans, inv = pairs(xs, True)
        sign = scans + (inv*(6*W+13)+inv+2) + (inv+1)
        return 3*W+7 + diagonal + sign + (8*W+16)

    setup = (3*(W+1)+2) + (2*n+2) + 1 + (2*n+2 + n*(2*(n-1)+4)+1)
    sweep = 1
    for digits in product(reversed(range(n)), repeat=n):
        xs = digits[::-1]
        scans, duplicates = pairs(xs, False)
        borrows = next((i for i, x in enumerate(xs) if x), n)
        decrement = borrows*(2*(n-1)+6) + (4 if borrows == n else 3)
        sweep += scans + (0 if duplicates else term(xs)) + 2 + duplicates + decrement + 1
    return setup + sweep + (n*n+1) + n


@lru_cache(None)
def check_base(n, W):
    """Exclude the per-one Z drain ticks and the conditional push onto Bad."""
    return det_ticks(n, W) + (W+2) + 1 + 1 + (n*n*(W+1)+1) + (n+1)


def check_ticks(n, W, det):
    ones = popcount(W, det)
    return check_base(n, W) + ones + (ones == 0)


def register(key):
    return key.removeprefix(".det").removeprefix(".")


@lru_cache(None)
def check_program(tab, wid, size, bad):
    """Isolate the determinant's private scratch, in particular its own Bad."""
    public = {".det.tab": tab, ".det.wid": wid, ".det.size": size, ".Bad": bad}

    def r(key):
        return public.get(key, "det"+key)

    return flow.program("check", arguments=(r,), extra={
        "MinorBuild": "check countOnes",
        "Determinant": "detFlow termFlow addIn signFlow negStep productFlow factorStep",
    })


class DetMachine(flow.Machine):
    """Run the parsed control on small stacks, interpreting the calls separately."""

    def record(self, tab, idx, wid, output):
        """HasseRecords.recordOp read path: skip, copy, rewind, emit."""
        table, index, width, dest = (self.stacks[k] for k in (tab, idx, wid, output))
        buf, tmp, cnt = [], [], []
        while True:
            copy = self.read(index) is None
            while self.read(width) is not None:
                bit = table.pop()
                buf.append(bit)
                if copy:
                    tmp.append(bit)
                cnt.append(True)
            while self.read(cnt) is not None:
                width.append(True)
            if copy:
                break
        while (bit := self.read(buf)) is not None:
            table.append(bit)
        while (bit := self.read(tmp)) is not None:
            dest.append(bit)

    def run(self, tree):
        op, *args = tree
        if op == "check":
            r = args[0] if args else register
            self.run(check_program(r(".det.tab"), r(".det.wid"), r(".det.size"), r(".Bad")))
        elif op == "readFlow":
            if len(args) == 4:
                return self.record(*args)
            kind, r = args[0]
            if kind == "ptbl":
                return self.record(r(".Ptab"), r(".det.idx"), r(".det.wid"), r(".det.tab"))
            assert kind == "tbl"
            self.record(r(".tab"), r(".idx"), r(".wid"), r(".rhs"))
        elif op in ("addFlow", "mulFlow", "negFlow") and isinstance(args[0], tuple):
            kind, r = args[0]
            assert kind == "alu"
            if op == "negFlow":
                src, out, saved = (self.stacks[r(k)] for k in (".lhs", ".out", ".saved"))
                carry = 1
                while (bit := self.read(src)) is not None:
                    carry, digit = divmod(carry + (not bit), 2)
                    saved.append(bool(digit))
                while (bit := self.read(saved)) is not None:
                    out.append(bit)
            else:
                regs = "lhs rhs out factor saved result quo".split()
                self.arithmetic({k: r("."+k) for k in regs}, op == "mulFlow")
        else:
            super().run(tree)


def check_source():
    for name, fields in [("alu", "lhs rhs out factor saved result quo"),
                         ("tbl", "tab idx wid cnt buf tmp rhs")]:
        expected = "⟨" + ",".join("r ."+k for k in fields.split()) + "⟩"
        assert reader["body"]("Determinant", name)[1] == expected


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]))


def check_matrix(rows, W, det):
    n = len(rows)
    bits = [bool((x >> j) & 1) for col in zip(*rows) for x in col for j in range(W+1)]
    # TableClock reads the records unsigned, including truncated inputs.
    data = [sum(int(b) << j for j, b in enumerate(bits[i:i+W+1]))
            for i in range(0, len(bits), W+1)]
    unsigned = [data[i::n] for i in range(n)]
    assert (determinant(unsigned)-det) % (1 << (W+1)) == 0
    m = DetMachine([], cost("checkCost", n, W))
    m.stacks.update(tab=bits[::-1], wid=[True]*(W+1), size=[True]*n, Bad=[True])
    op, compute, inspect = check_program("tab", "wid", "size", "Bad")
    assert op == ".seq"
    m.run(compute)
    assert m.clock == det_ticks(n, W)
    assert m.contents()["det.det.acc"] == [bool((det >> j) & 1) for j in range(W+1)]
    m.run(inspect)
    zero = det % (2**(W+1)) == 0
    assert m.contents() == {"wid": [True]*(W+1), "Bad": [True]*(1+zero)}
    assert m.clock == check_ticks(n, W, det)


def simulate(large=False):
    """Check complete minor tests, including zero, negative and wrapped results."""
    from random import Random

    rng = Random(187)
    runs = 0
    for n in range(1, 5):
        for W in (0, 1, 4, 8):
            for seed in (0, 1, -1, None):
                rows = [[rng.randint(-16, 16) if seed is None else
                         (seed if i == j == 0 else int(i == j)) for j in range(n)]
                        for i in range(n)]
                check_matrix(rows, W, determinant(rows))
                runs += 1
    if large:
        # Every tuple in the two larger orders needed at h=2.
        for n in (5, 6):
            rows = [[int(i+j == n-1) for i in range(n)] for j in range(n)]
            check_matrix(rows, 2, determinant(rows))
            runs += 1
    for n in range(1, 7):
        for W in (0, 1, 8, 666108795):
            assert tuple_sum(n, W) == det_ticks(n, W)
            assert check_base(n, W)+W+1 <= cost("checkCost", n, W)
            assert check_ticks(n, W, -1)-check_ticks(n, W, 1) == W
    return runs


if __name__ == "__main__":
    import argparse

    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="include orders 5 and 6")
    args = parser.parse_args()
    check_source()
    print(f"Checked {simulate(args.large)} determinant tests at orders 1 through {6 if args.large else 4}.")
    print("Matched 24 tuple sums at orders 1 through 6, including the original grid width.")
