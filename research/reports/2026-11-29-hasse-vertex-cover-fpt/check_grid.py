"""Transition counts for the original grid, including determinant inspections.

The model computes the setup and all fixed costs without running the
machine. Only the bit counts of the determinant words vary with the
point. Sum opposite signs exactly and bound the remaining positive
words after the leading coefficient dominates. No recursion is timed.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from os.path import commonprefix

import check_flow as flow
import check_interpolation as interp
from check_grid_det import popcount
from check_grid_minors import GridMinorMachine, isolated_sweep, minors_base, minors_extra
from check_grid_setup import TableMachine, dimensions, setup_programs, setup_ticks
from check_lagrange import cost, reader
from check_width import primitive


def check_source():
    for module, name, expected in [
        ("GridFilter", "gridRoundTicks", "(c*M*(25*(W+1)+23)+2) + m + 2 + (failures+1)"),
        ("GridFilter", "filterTicks", "(3*(c*M*(W+1))+3) + "
         "((∑ j ∈ Finset.range G, (let v := visit j; gridRoundTicks M c W v.1 v.2 + 1)) + G + 2) + "
         "(c*M*(W+1)+1)"),
        ("GridFilter", "filter", ".seq (copyWord (g .Dt) (g (.minor .Ptab)) (g (.minor .T)) (g .T')) "
         "(.seq (times (g .G) (g .G') (gridRound g)) (dropAll (g (.minor .Ptab))))"),
        ("GridFilter", "gridRound", ".seq (addB g) (.seq (Minor.minors fun x => g (.minor x)) "
         "(.seq (mark (g (.minor .Bad)) (g .Mask)) (dropAll (g (.minor .Bad)))))"),
        ("GridFilter", "mark", ".test (emptyCode Z) (put A true) (put A false)"),
        ("GridFilter", "addB", "addTable (g (.minor (.det .wid))) (g .Wd') (g (.minor .Ptab)) "
         "(g .Bt) (g .Out) (g .Bt') (g .X) (g (.minor .T)) (g .T') "
         "(Det.alu fun x => g (.minor (.det x)))"),
        ("MinorBuild", "checkTicks", "m + (W+2) + 1 + 1 + (n*n*(W+1)+1) + (n+1) + "
         "(enc (W+1) x).count true + bad W x"),
        ("MinorBuild", "bad", "if (enc (W+1) x).count true = 0 then 1 else 0"),
        ("MinorBuild", "check", ".seq (Det.detFlow (r ∘ Reg.det)) "
         "(.seq (countOnes (r (.det .acc)) (r .Z)) "
         "(.seq (.test (emptyCode (r .Z)) (put (r .Bad) true) .nop) "
         "(.seq (dropAll (r .Z)) (.seq (dropAll (r (.det .tab))) (dropAll (r (.det .size)))))))"),
    ]:
        assert " ".join(reader["body"](module, name)[1].split()) == expected, name


def filter_base(M, c, W, G):
    """Copy the initial table, advance it G times and drain the final one.
    In addition to this charge a zero costs one push and one drain tick.
    """
    table = c*M*(W+1)
    add = c*M*(25*(W+1)+23)+2
    each = add + minors_base(M, c, W) + 2 + 1
    return (3*table+3) + G*(each+2)+2 + (table+1)


def filter_ticks(W, G, D, B):
    """Enumerate small grids, allowing signed overflow in the test cases."""
    M, c = len(D), len(D[0])
    ticks, mask = filter_base(M, c, W, G), []
    for t in range(1, G+1):
        bits, zeros = minors_extra(M, c, W, lambda i, j: D[i][j] + t*B[i][j])
        ticks += bits + 2*zeros
        mask.append(zeros == 0)
    return ticks, mask[::-1]


def valuation(x):
    assert x
    return (x & -x).bit_length()-1


def valuation_sum(p, lo, hi):
    """Sum v2(p(t)) on [lo,hi] without a zero in the interval.

    Factor the common power of two from the coefficients. For each
    parity on which the polynomial is even, substitute t=2u+b.
    All coefficients on this child are even and the range contracts.
    """
    if hi < lo:
        return 0
    if hi == lo:
        return valuation(interp.at(p, lo))
    e = min(valuation(x) for x in p if x)
    total = e*(hi-lo+1)
    p = tuple(x >> e for x in p)
    if not p[0] % 2:
        even = tuple(x << i for i, x in enumerate(p))
        total += valuation_sum(even, (lo+1)//2, hi//2)
    if not sum(p) % 2:
        odd = tuple(sum(comb(j, i)*p[j] for j in range(i, len(p))) << i
                    for i in range(len(p)))
        total += valuation_sum(odd, lo//2, (hi-1)//2)
    return total


@lru_cache(None)
def groups(h):
    """The sorted augmented polynomial has the constant column FIRST.
    Moving it and row j (zero-based) to the end gives net sign (-1)^j.
    At order k there are k//2 opposite pairs and k%2 positive copies.
    Each ordinary determinant occurs just once with its original sign.
    """
    assert h in (0, 1, 2)
    M, c, _, _ = dimensions(h, 0)
    counts = Counter(interp.minor_polynomials(h))
    counts[True, (1,)] = M
    groups = []
    for (aug, p), count in counts.items():
        k = len(p) if aug else 1
        assert p[-1] > 0
        groups.append((p, count*(k//2), count*(k%2)))
    assert sum(2*a+b for _, a, b in groups) == sum(
        comb(c, k)*comb(M, k)*((k > 0)+M-k) for k in range(min(c, M)+1))
    return groups


def corrections(h, W, lo, hi, *, exact=False):
    """Return the interval for the one-bit drains and the exact zero count.
    The only uncertainty is the sum of unpaired popcounts on positive tails.
    """
    assert 1 <= lo <= hi
    fixed = low = high = failures = 0
    for p, pairs, single in groups(h):
        # Triangle bound also rules out modular wrap for either sign.
        width = interp.at(tuple(map(abs, p)), hi).bit_length()
        assert width <= W
        last = min(hi, sum(map(abs, p[:-1])) // p[-1])
        for t in range(lo, last+1):
            x = interp.at(p, t)
            fixed += (pairs+single)*popcount(W, x) + pairs*popcount(W, -x)
            failures += (2*pairs+single)*(x == 0)
        first = max(lo, last+1)
        if first > hi:
            continue
        # For x > 0, ones(-x) = W+1 - ones(x-1).
        # The increment from x-1 to x changes 1-v2(x) bits in net.
        count = hi-first+1
        zeros = valuation_sum(p, first, hi)
        fixed += pairs*((W+2)*count - zeros)
        if single:
            if len(p) == 1:
                fixed += single*count*p[0].bit_count()
            elif exact:
                fixed += single*sum(interp.at(p, t).bit_count() for t in range(first, hi+1))
            else:
                low += single*count
                high += single*(width*count - zeros)
    return fixed+low, fixed+high, failures


def grid_interval(h, n, *, exact=False):
    M, c, W, G = dimensions(h, n)
    base = setup_ticks(h, n) + filter_base(M, c, W, G)
    low, high, failures = corrections(h, W, 1, G, exact=exact)
    low += base + 2*failures
    high += base + 2*failures
    assert low <= high <= cost("gridOfCost", h, n)
    return low, high, failures


def check_corrections():
    """Compare compressed signs and valuations to separate appended rows."""
    cases = 0
    for h, ranges in [(0, [(1, 9)]), (1, [(1, 32), (100, 126)]),
                      (2, [(1, 2), (3, 7), (60555266, 60555268)])]:
        M, c, W, _ = dimensions(h, 3)
        D, B = interp.entries(h)
        for lo, hi in ranges:
            bits = failures = 0
            for t in range(lo, hi+1):
                b, f = minors_extra(M, c, W, lambda q, p: D[q][p]+t*B[q][p])
                bits += b
                failures += f
                cases += 1
            assert corrections(h, W, lo, hi, exact=True) == (bits, bits, failures)
            a, b, f = corrections(h, W, lo, hi)
            assert a <= bits <= b and f == failures
    return cases


PROBES = [
    (6, 4, [[1], [-2]], [[1], [1]]),
    (6, 3, [[0], [0]], [[1], [2]]),
    (3, 3, [[2, 1], [1, -1], [0, 1]], [[1, 1], [2, 4], [3, 9]]),
    (1, 2, [[0, 0], [0, 0]], [[2, 1], [0, 2]]),
]


def filter_program():
    """Compose the four source expressions pinned by check_source.

    Expand the table loops with Grid's bitCode, not Reader's. Keep
    the grid's restore stack T' separate from the minor scratch T.
    """
    local = {name: (args.split(), reader["body"]("GridFilter", name)[1], name == "bitCode")
             for name, args in [("bitCode", "A B"), ("popWord", "I I' A B T"),
                                ("mark", "Z A"), ("backStep", "I I' P Bt Out Bt' T"),
                                ("addStep", "I I' P Bt Out Bt' X T T' u"),
                                ("addTable", "I I' P Bt Out Bt' X T T' u")]}
    unit = {key: "det.det."+key for key in "lhs rhs out factor saved result quo".split()}
    add = flow.program("addTable", local_defs=local,
                       arguments=("wid", "Wd'", "Ptab", "Bt", "Out", "Bt'", "X", "T", "T'", unit))
    mark = flow.program("mark", local_defs=local, arguments=("Bad", "Mask"))
    step = (".seq", add, (".seq", ("minors",), (".seq", mark, primitive("dropAll", "Bad"))))
    return (".seq", primitive("copyWord", "Dt", "Ptab", "T", "T'"),
            (".seq", flow.program("times", arguments=("G", "G'", step)), primitive("dropAll", "Ptab")))


def measured_filter(W, G, D, B):
    """Reassemble the filter clock using fresh four-stack machines."""
    M, c = len(D), len(D[0])
    ticks, mask = 4*c*M*(W+1) + 6, []
    for t in range(1, G+1):
        m, bad = isolated_sweep(M, c, W, lambda i, j: D[i][j]+t*B[i][j])
        ticks += (c*M*(25*(W+1)+23)+2) + m + 2 + (bad+1) + 2
        mask.append(bad == 0)
    return ticks, mask[::-1]


def simulate():
    """Test all ten predictions independently on small Boolean stacks."""
    sizes, tables = setup_programs()
    program = filter_program()
    visits = 0

    def run(initial, clock, mask):
        m = GridMinorMachine([], 1_000_000)
        m.stacks.update({k: v[::-1] for k, v in initial.items()})
        m.run(program)
        assert m.contents() == dict(initial, Mask=mask)
        assert m.clock == clock, (m.clock, clock)

    for n in range(6):
        m = TableMachine([], 1_000_000)
        m.stacks[".size"] = [True]*n
        m.run(sizes)
        m.run(tables)
        ports = {".size": ".size", "slot.grid": "G", "grid.Wd": "wid", "grid.Qc": "Mz"}
        initial = {ports[k]: v for k, v in m.contents().items()}
        _, _, W, G = dimensions(0, n)
        assert initial == {k: [True]*v for k, v in
                           [(".size", n), ("G", G), ("wid", W+1), ("Mz", 2)] if v}
        split = measured_filter(W, G, [[], []], [[], []])
        assert split == (grid_interval(0, n)[0]-m.clock, [True]*G)
        visits += G
        run(initial, *split)
    for W, G, D, B in PROBES:
        def table(rows):
            return [bool((x >> j) & 1) for col in zip(*rows) for x in col for j in range(W+1)]

        split = measured_filter(W, G, D, B)
        assert split == filter_ticks(W, G, D, B)
        visits += G
        run(dict(Mz=[True]*len(D), Cn=[True]*len(D[0]), wid=[True]*(W+1),
                 G=[True]*G, Dt=table(D), Bt=table(B)), *split)
    return visits


def predictions():
    """Ten small clocks for the coordinator's independent Lean simulation."""
    for n in range(6):
        low, high, zeros = grid_interval(0, n)
        assert low == high and zeros == 0
        yield f"Grid h 0 n {n} ticks {low}."
    for i, (W, G, D, B) in enumerate(PROBES):
        ticks, bits = filter_ticks(W, G, D, B)
        yield f"Grid filter {i} ticks {ticks} mask {sum(int(b) << j for j, b in enumerate(bits))}."


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_source()
    print(f"Matched {simulate()} isolated minor sweeps with ten unsplit filter runs.")
    print(*predictions(), sep="\n")
    print(f"Checked all minor orientations at {check_corrections()} points.")
    low, high, failures = grid_interval(2, 3)
    assert failures == 5
    print(f"h=2 n=3 grid [{low}, {high}], {failures} zero tests, "
          f"{len(commonprefix([str(low), str(high)]))} common leading digits.")
    from check_production import components
    _, clean, prepare, sweep, setup, _ = components(2, 3)
    base = clean + prepare + sweep + setup
    prefix = commonprefix([str(base+low), str(base+high)])
    print(f"Excluding recursion, {len(prefix)} of {len(str(base+high))} digits agree.")
