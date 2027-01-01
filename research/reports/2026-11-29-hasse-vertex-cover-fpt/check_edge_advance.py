"""Cross-check the first-advance source against the independent clock models.

The writer samples run at signed widths 1, 2 and 3. The final comparison
uses the actual pair widths. This checks arithmetic, not a machine run.
"""
from ast import literal_eval
from math import factorial
from pathlib import Path
import re

from check_grid_det import det_ticks
from check_interpolation import dimensions
from check_lagrange import reader
from check_successor_clock import (addresses, basis, decode, keep, length, ordinary,
                                   right, successor, table_times)
from check_unit_clock import offsets


def stored(name, key):
    text = Path(__file__).with_name(f"HasseEdgeWrite{name}.lean").read_text()
    value, = re.findall(rf"private def {key} : List .*? :=\s*(\[.*?\])", text, re.S)
    return literal_eval(value)


def searches(bound):
    """Reconstruct the price of every address search before the final drop."""
    blocks = basis(bound, 2)
    return [offsets(bound, 2)[1] + 3*length(a)+3 + sum(
        keep(bound, b) + 3*min(i, j)+3+j+2 for j, b in enumerate(blocks))
            for i, a in enumerate(blocks)]


def writer_samples():
    """Return one triple per block and the right-side charges per width."""
    m = (1,)*6
    cols, rows = addresses(6, 2)
    column = sum(decode(6, 2, p, False)+2*length(b)+2+k+1
                 for p, (b, k) in enumerate(cols))
    row = sum(decode(6, 2, q, True) for q in range(len(rows)))
    assert (column, row) == (4446372, 2442132)
    batches, rhs = [], []
    for W in (1, 2, 3):
        batches.append([sum(ordinary(2, W, m, a, tag, b, k)
                            for b, k in cols[i:i+6] for a, tag in rows)
                        for i in range(0, len(cols), 6)])
        rhs.append(sum(right(2, W, m, 0, a, tag) for a, tag in rows))
        common = 140952*W+169176+168*column+169*row+sum(batches[-1])+rhs[-1]
        assert common == 16716*W**2 + 673827*W + 1163848833
        assert sum(table_times(2, W, m, 2, 0))-168*common == 6306236496
    assert rhs == [1096242, 1473633, 1878408]
    return list(zip(*batches, strict=True))


def read_prices():
    """Read the width polynomials using the existing arithmetic parser."""
    constants = {"Nat.factorial 168": factorial(168), "168^168": 168**168,
                 "168^166": 168**166, "Det.borrowSum 168 168": sum(168**i for i in range(168))}
    prices = {}
    for name in ("edgeDetTime", "edgeFirst"):
        args, expr = reader["body"]("EdgeAdvance", name)
        assert args == "(W : ℕ)"
        if name == "edgeDetTime":
            for key, value in constants.items():
                assert expr.count(key) == 1
                expr = expr.replace(key, str(value))
        prices[name] = (["W"], [expr])
    return prices


def first_price(W):
    return successor(2, W, (1,)*6, (1, 1), 0, False) + 11*(W-1)+25


def predictions():
    for n in range(4, 7):
        W = dimensions(2, n)[2]
        yield f"EdgeAdvance n {n} determinant {det_ticks(168, W-1)} ticks {first_price(W)}."


def check_prices(prices):
    for W in [1, 2, 3, 4, 5, 679] + [dimensions(2, n)[2] for n in range(4, 7)]:
        def charge(name):
            return reader["evaluate"](prices, name, reader["polynomial"](W))

        assert charge("edgeDetTime") == {"": det_ticks(168, W-1)}
        assert charge("edgeFirst") == {"": first_price(W)}


def check():
    assert stored("Decode", "columns") == searches(6)
    assert stored("Decode", "rows") == searches(5)
    assert stored("Entries", "samples") == writer_samples()
    check_prices(read_prices())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
    print("Matched 49 searches, 84 ordinary batches, three right-side sums and nine advance prices.")
