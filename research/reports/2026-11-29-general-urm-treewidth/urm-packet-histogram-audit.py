"""Graph-only packet replay on separator groupings against literal matchings.

The field formats follow URMPostorderPacket, Format, Cold and Probe.
This uses the Python signed-forest tables. Their internal keys and
collection order can differ from those of the Lean program.
"""
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys


def sibling(filename):
    path = Path(__file__).with_name(filename)
    spec = spec_from_file_location(path.stem, path)
    module = module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


dp = sibling("urm-signed-count-replay.py")
separator = sibling("urm-separator-audit.py")


def word(value, width):
    """Least significant bit first, with signed inputs in two's complement."""
    return format(value % (1 << width), f"0{width}b")[::-1] if width else ""


def packet(rows):
    p = max((v.bit_length() for row in rows for v in row[:2]), default=0)
    magnitude = max([1] + [abs(row[-1]) for row in rows])
    w = max(1, len(rows).bit_length()) + (magnitude - 1).bit_length()
    header = "".join("1" * n + "0" for n in (p, w, len(rows)))
    body = "".join(word(u, p) + word(v, p) + word(req, 1) + word(allow, 1)
                   + word(cost, w+1) for u, v, req, allow, cost in rows)
    assert len(body) == len(rows) * (2*p + w + 3)
    return header + body


class Reader:
    def __init__(self, bits):
        self.bits = bits
        self.pos = 0

    def unary(self):
        end = self.bits.index("0", self.pos)
        n = end - self.pos
        self.pos = end + 1
        return n

    def take(self, n):
        start = self.pos
        self.pos += n
        if self.pos > len(self.bits):
            raise ValueError("short field")
        return self.bits[start:self.pos]

    def unsigned(self, n):
        return int(self.take(n)[::-1] or "0", 2)

    def signed(self, n):
        return self.unsigned(n-1) - (self.unsigned(1) << (n-1))

    def packet(self):
        p, w, m = self.unary(), self.unary(), self.unary()
        rows = [(self.unsigned(p), self.unsigned(p), self.unsigned(1),
                 self.unsigned(1), self.signed(w+1)) for _ in range(m)]
        return rows, w


def evaluate(rows, shape, width):
    """Bottom-up version of Shape.build, tracking boundary by incidence count."""
    edges = [row[:2] for row in rows]
    total = Counter(v for edge in edges for v in edge)
    leaf = {((), ()): (0, (1,))}
    if shape is None:
        assert not rows and width == 0
        return leaf[(), ()], 1

    pending = [shape]
    done = []
    visited = []
    peak_bag = 0
    while pending:
        q = pending.pop()
        if isinstance(q, tuple):
            left, right = q
            pending.extend((None, right, left))
            continue
        if q is not None:
            visited.append(q)
            u, v, req, allow, cost = rows[q]
            counts = Counter((u, v))
            bag = tuple(sorted((u, v)))
            table = dp.edge(bag, dp.align((), bag, leaf), u, v, req, not allow, cost)
            nodes = 4  # Empty leaf, two vertex introductions, one edge.
        else:
            rc, rb, rt, rn = done.pop()
            lc, lb, lt, ln = done.pop()
            counts = lc + rc
            # A vertex at the fork occurs in both subtrees or in the exterior.
            bag = tuple(sorted(set(lb) | set(rb)))
            assert set(bag) == (lc.keys() & rc.keys()) | {
                v for v in counts if counts[v] < total[v]}
            table = dp.join(bag, dp.align(lb, bag, lt), dp.align(rb, bag, rt))
            nodes = ln + rn + 2*len(bag) - len(lb) - len(rb) + 1
        peak_bag = max(peak_bag, len(bag))
        boundary = tuple(v for v in bag if counts[v] < total[v])
        nodes += len(bag) - len(boundary)
        done.append((counts, boundary, dp.align(bag, boundary, table), nodes))

    assert sorted(visited) == list(range(len(rows))) and peak_bag == width + 1
    [(counts, boundary, result, nodes)] = done
    assert counts == total and not boundary and result.keys() <= {((), ())}
    assert nodes <= 1 + 5*len(rows) + (len(rows)-1)*(width+3)
    return result.get(((), ())), nodes


def coefficient_width(b, d):
    log = (b+1).bit_length() - 1
    state = (log+3)*(15*b+2)
    branch = (log+4)*(7*b+1)+1
    return 2*state + branch + branch*d + 2


def reply(answer, w, h, d):
    if answer is None:
        return "0" * (1 + w+1 + h*(d+1))
    score, coeff = answer
    assert len(coeff) <= d+1 and abs(score) < 1 << w
    assert all(0 <= x < 1 << (h-1) for x in coeff)
    fields = "".join(word(x, h) for x in coeff)
    return "1" + word(score, w+1) + fields + "0" * (h*(d+1-len(coeff)))


def read_reply(reader, w, h, d):
    if reader.unsigned(1):
        return reader.signed(w+1), [reader.signed(h) for _ in range(d+1)]
    if "1" in reader.take(w+1 + h*(d+1)):
        raise ValueError("nonzero absent-answer padding")
    return None


def oracle(rows, d):
    """Every perfect matching on a fixed endpoint set occurs in one bucket.

    Test uniqueness before applying either mask. Even a forbidden edge can
    create an alternative perfect matching in the induced graph.
    """
    buckets = defaultdict(list)
    for k in range(len(rows)+1):
        for chosen in combinations(range(len(rows)), k):
            vertices = frozenset(x for i in chosen for x in rows[i][:2])
            if len(vertices) == 2*k:
                buckets[vertices].append(chosen)
    candidates = []
    for choices in buckets.values():
        if len(choices) != 1:
            continue
        chosen = choices[0]
        if all((not req or i in chosen) and (allow or i not in chosen)
               for i, (_, _, req, allow, _) in enumerate(rows)):
            candidates.append((sum(rows[i][-1] for i in chosen), len(chosen)))
    if not candidates:
        return None
    optimum = max(score for score, _ in candidates)
    hist = [0] * (d+1)
    for score, size in candidates:
        if score == optimum:
            hist[size] += 1
    return optimum, hist


def check(rows, stats, tree=None):
    suffix = "10011"
    bits = packet(rows)
    reader = Reader(bits + suffix)
    decoded, w = reader.packet()
    assert decoded == rows and reader.bits[reader.pos:] == suffix
    if tree is None:
        tree = separator.construct([row[:2] for row in decoded])
    answer, d = evaluate(decoded, tree.shape, tree.width)
    h = coefficient_width(tree.width+1, d)
    output = reply(answer, w, h, d)
    reader = Reader(output + suffix)
    result = read_reply(reader, w, h, d)
    expected = oracle(rows, d)
    assert reader.bits[reader.pos:] == suffix and result == expected, (rows, result, expected)
    stats["packets"] += 1
    stats["infeasible"] += result is None
    stats["ties"] += result is not None and sum(result[1]) > 1
    stats["joins"] += max(0, len(rows)-1)
    stats["widest"] = max(stats["widest"], tree.width)
    stats["longest"] = max(stats["longest"], d)


def main():
    assert packet([]) == "0100"
    assert packet([(2, 1, 1, 0, -2)]) == "11011010" + "011010011"
    stats = Counter()
    rng = Random(19783)
    edges = list(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if mask >> i & 1]
        check([(*e, 0, 1, 0) for e in graph], stats)
        rng.shuffle(graph)
        check([(*(e if rng.randrange(2) else e[::-1]), rng.randrange(2), rng.randrange(2),
                rng.choice((-2**100, -1, 0, 3, 2**100))) for e in graph], stats)

    # All mask pairs on a cycle, including contradictory requirements and
    # a forced perfect matching with both alternative edges forbidden.
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    for flags in product(range(4), repeat=len(cycle)):
        check([(*e, f >> 1, f & 1, c) for e, f, c in zip(cycle, flags, (-3, 4, 0, 4))],
              stats)

    sparse = [2**256 + 37*i for i in range(10)]
    for graph in [
        [(i, i+1) for i in range(9)],
        [(0, i) for i in range(1, 10)],
        [(2*i, 2*i+1) for i in range(5)],
        [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)],
        [(i, (i+1) % 8) for i in range(8)],
    ]:
        check([(sparse[i], sparse[j], 0, 1, 0) for i, j in graph], stats)
        check([(sparse[j], sparse[i], k == 0, k != 1, (-1)**(k+1) * 2**100)
               for k, (i, j) in enumerate(graph)], stats)
    print("PASS graph packets, separator shapes, signed histograms and reply suffixes",
          dict(stats))


if __name__ == "__main__":
    main()
