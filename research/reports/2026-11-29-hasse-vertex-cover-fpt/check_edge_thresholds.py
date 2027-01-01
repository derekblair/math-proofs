"""Bracket both one-edge clocks before either grid batch calculation.

Use the fixed charge, the parsed first advance and the crude per-mask
inspection bound. Only after finding the exponents, compare with the
stored predictions and the statements of the replay and audit files.
"""
from hashlib import sha256
from itertools import permutations
import json
from math import comb, factorial
from pathlib import Path
import re

from check_clock_lean import DRIVER
from check_edge_advance import read_prices
from check_grid_growth import fixed, production_fixed
from check_grid_setup import dimensions as grid
from check_interpolation import dimensions
from check_lagrange import positive, reader
from check_outside_clock import timing
from check_successor_clock import edge_parts, signs

HERE = Path(__file__).resolve().parent


def bracket(n, prices):
    m = n-3
    assert 0 <= m <= 3
    M, c, width, points = grid(2, n)
    G, _, W = dimensions(2, n)
    assert (M, c, points) == (6, 10, G)
    assert G == n+60555265
    inspections = G * 2**(c+M) * ((M+1)*(width+3))
    common = production_fixed(2, n) + positive(G-1, W, n*n+2)
    outside = timing(n, {(0, 1)}).total
    assert timing(n, {(0, 1)}, adaptive=True).total == outside+11
    known = fixed(2, n)
    first = reader["evaluate"](prices, "edgeFirst", reader["polynomial"](W))[""]
    unit = 5688*W**2 + 206049*W + 839536
    work = m*first + comb(m, 2)*(192024*W+234696)
    extra = m*384*(W+1)
    assert (unit, work, extra) == edge_parts(W, m)
    # All retained roots pay the unsigned charge. Only 2 and 4 avoid the surcharge.
    assert signs() == 2
    lower = outside + (G-1)*(unit+work) + (G-3)*extra + known + common
    return lower, lower+inspections+11, known, outside


def threshold(lo, hi):
    assert 1 < lo <= hi
    k = (lo-1).bit_length()
    assert 2**(k-1) < lo and hi <= 2**k
    return k


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    prices = read_prices()
    brackets = []
    for n in range(3, 7):
        lo, hi, fixed_grid, outside = bracket(n, prices)
        k = threshold(lo, hi)
        count = sum(p[0] < p[1] for p in permutations(range(n)))
        assert count == factorial(n)//2
        brackets.append((n, lo, hi, fixed_grid, outside, k, count))
        print("Labels", n, "fixed digits", len(str(lo)), "inspection allowance", hi-lo-11,
              "doubling exponent", k, "count", count)
    print("Brackets SHA-256", sha256(repr(brackets).encode("ascii")).hexdigest())
    readings = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
    replay = DRIVER["source"](HERE/"HasseEdgeReplay.lean")
    audit = DRIVER["source"](DRIVER["AUDIT"])
    controller = DRIVER["source"](HERE/"HasseEdgeController.lean")
    fixed_source = DRIVER["source"](HERE/"HasseEdgeFixed.lean")
    for (n, lo, hi, fixed_grid, outside, k, count), row in zip(brackets, readings, strict=True):
        assert n == row["n"] and int(row["paired"])-int(row["grid"])+fixed_grid == lo
        assert lo <= int(row["paired"]) == int(row["adaptive"])-11 <= hi-11
        assert f"gridFixed 2 {n} = {fixed_grid}" in fixed_source
        assert f"outsideTicks (oneEdge {n-3}) = {outside}" in controller
        for source in (replay, audit):
            assert re.findall(rf"\bEdgeReplay {n-3} (\d+) (\d+)\b", source) == [(str(k), str(count))]
    print("Matched both source statements, four fixed grid costs and all eight clock predictions.")


if __name__ == "__main__":
    check()
