"""Which edge floors would lift the 34-vertex floor above 119 edges.

Reads the floor tables, cutoffs and separately proved floors from the
mirrored Lean sources. For a triangle-free graph G whose independence
number is at most k, each neighborhood is independent. Therefore
n e(G) = sum over v of e(G - N[v]) + sum over v of d(v)^2. Each G - N[v] has
independence number at most k - 1 and n - 1 - d(v) vertices, and
d(v) <= k. A supporting line a d + b below 2 e_{k-1}(n - 1 - d) + 2 d^2
then gives mass >= n b / (n - a). This is the averaging that `checkLine`
in RamseyEdges.lean certifies with explicit (a, b).
"""
from fractions import Fraction
from math import ceil
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[3] / "lean" / "MathProofs" / "Erdos151"
EDGES = (SOURCE / "RamseyEdges.lean").read_text()


def tables():
    body = EDGES.split("def coefficients", 1)[1].split("\n\n", 1)[0]
    result = {}
    for k, rows in re.findall(r"\|\s*(\d+)\s*=>\s*\[(.*?)\]", body, re.S):
        result[int(k)] = [int(f) for f, _, _ in re.findall(r"\((\d+),(\d+),(\d+)\)", rows)]
    return result


def proved():
    pattern = (r"^theorem Thin\.\w+ \(h : Thin G S (\d+)\) \(n : S\.card = (\d+)\) : "
               r"(\d+) ≤ mass G S")
    found = {}
    for path in SOURCE.glob("*.lean"):
        for k, n, mass in re.findall(pattern, path.read_text(), re.M):
            found[int(k), int(n)] = max(found.get((int(k), int(n)), 0), int(mass) // 2)
    return found


CUTOFF = [int(c) for c in re.search(r"def cutoff.*?\[([\d,]+)\]", EDGES).group(1).split(",")]
TABLE = tables()
PROVED = proved()


def averaged(k, n, below, cutoff):
    """Least even mass allowed by every supporting line, halved to edges."""
    f = {d: 2 * below(n - 1 - d) + 2 * d * d
         for d in range(k + 1) if 0 <= n - 1 - d < cutoff}
    best = 0
    for a in range(n):
        b = min(value - a * d for d, value in f.items())
        mass = ceil(Fraction(n * b, n - a))
        best = max(best, mass + mass % 2)
    return best // 2


def lift(extra=(), cutoffs=None):
    """The 34-vertex floor averaged from Lean's tables, its other proved floors and `extra`.

    The target `Thin.no118` itself is not an input."""
    cut = list(CUTOFF if cutoffs is None else cutoffs)
    inputs = {key: value for key, value in PROVED.items() if key != (8, 34)}
    floor = {}
    for k in range(5, 9):
        for n in range(cut[k]):
            known = max(TABLE[k][n], inputs.get((k, n), 0), dict(extra).get((k, n), 0))
            if k > 5 and n > k:
                known = max(known, averaged(k, n, lambda q, k=k: floor[k - 1, q], cut[k - 1]))
            floor[k, n] = known
    return floor[8, 34]


assert TABLE[8][34] == 118 and PROVED[8, 34] == 119
assert PROVED[6, 20] == 43 and PROVED[7, 26] == 70 and PROVED[7, 27] == 78
assert TABLE[6][19] == 36 and TABLE[6][21] == 49
assert lift() == 119
cases = {
    "e(3,7,19) >= 37 and e(3,7,20) >= 44": [((6, 19), 37), ((6, 20), 44)],
    "e(3,7,20) >= 44 and e(3,7,21) >= 51": [((6, 20), 44), ((6, 21), 51)],
}
for name, extra in cases.items():
    assert lift(extra) == 121, name
    print(f"{name}: e(3,9,34) >= {lift(extra)}")
for single in [((6, 19), 37), ((6, 20), 44), ((6, 21), 51), ((6, 22), 60)]:
    assert lift([single]) == 119, single
for extra in [[((5, 16), 32), ((5, 17), 40)], [((6, 19), 37), ((6, 21), 51)]]:
    assert lift(extra) == 119, extra
sharper = list(CUTOFF)
sharper[6], sharper[7], sharper[8] = 23, 28, 36
assert lift(cutoffs=sharper) == 119
print("Lean's floors give 119. Each single improvement, the 16- and 17-vertex",
      "(3,6) floors 32 and 40, and the sharper cutoffs 23, 28 and 36 leave 119.")
