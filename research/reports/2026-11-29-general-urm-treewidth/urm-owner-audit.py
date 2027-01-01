"""Compare raw first-owner tapes with the independent bag and shape export."""

from collections import Counter
import json
from pathlib import Path
from runpy import run_path
import sys


def visit(tree):
    if tree is None:
        return
    vertices, _, left, right = tree
    if (left is None) != (right is None):
        raise ValueError("one child missing")
    yield set(vertices), "L" if left is None else "F"
    yield from visit(left)
    yield from visit(right)


def verify(edges, group, receipt):
    _, j, _, tree, expected_shape = group
    p, steps, sample, length, tape, shape = receipt
    if any(type(n) is not int for n in (p, steps, sample, length)) or not isinstance(tape, str):
        raise ValueError("invalid receipt fields")
    labels = {v for e in edges for v in e}
    m, d = len(edges), len(labels)
    bags = list(visit(tree))
    if p != max(labels, default=0).bit_length() or shape != expected_shape:
        raise ValueError("width or ordered shape")
    # Search all bags separately for each occurrence, including later hits.
    owners, overlaps = [], 0
    for x, y in edges:
        hits = [i for i, (bag, _) in enumerate(bags) if x in bag and y in bag]
        if not hits:
            raise ValueError("uncovered occurrence")
        owners.append(hits[0])
        overlaps += len(hits) > 1
    expected = "".join(tag + "".join("1" if i == owner else "0" for owner in owners)
                       for i, (_, tag) in enumerate(bags))
    if tape != expected[::-1]:
        raise ValueError("ownership tape")
    sizes = [len(bag) for bag, _ in bags]
    symbols = sum(1 + h*(p+1) for h in sizes)
    if length != symbols or len(bags) > 2*d+1 or max(sizes) > 4*j+1:
        raise ValueError("file volume")
    restore = j + d*(p+1) + 2*m*p + 3
    claims = (len(bags)+1)*(2*m+3)
    probes = sum(m*(2*p + 2*(h*(3*p+4)+3) + 5) + m*p+m+3 for h in sizes)
    cost = restore + 2*symbols + len(bags) + probes + claims + 3
    # Three suffix bits, w=4, stride 2p+7, seven payload bits per occurrence.
    initial = 3+4+2*p+7+7*m + 4*p+m+2*symbols + j+d*(p+1)+2*m*p + 11
    if steps != cost or not initial <= sample <= initial+steps:
        raise ValueError("time or storage")
    return Counter(files=1, bags=len(bags), rows=m, overlaps=overlaps,
                   empty_groups=len(bags)-len(set(owners)), symbols=length,
                   output=len(tape), steps=steps)


def corruptions(row):
    p, steps, _, length, tape, _ = row
    for field, value in [(0, p+1), (1, steps-1), (2, 0), (3, length+1),
                         (4, tape[:-1]), (4, tape+"0"), (5, -1)]:
        yield row[:field] + [value] + row[field+1:]
    flip = {"0": "1", "1": "0", "F": "L", "L": "F"}
    for i, bit in enumerate(tape):
        yield row[:4] + [tape[:i]+flip[bit]+tape[i+1:]] + row[5:]


def main(groups, receipts):
    cases = run_path(str(Path(__file__).with_name("urm-group-audit.py")))["cases"]
    totals = Counter()
    with open(groups) as left, open(receipts) as right:
        for i, (edges, group, receipt) in enumerate(zip(cases(), left, right, strict=True)):
            try:
                tree, row = json.loads(group), json.loads(receipt)
                totals.update(verify(edges, tree, row))
                for bad in corruptions(row):
                    try:
                        verify(edges, tree, bad)
                    except ValueError:
                        totals["rejected"] += 1
                    else:
                        raise ValueError("accepted a corrupted receipt")
            except ValueError as exc:
                raise ValueError(f"file {i}: {exc}") from exc
    print("PASS physical ownership, restored packets and trimmed shapes", dict(totals))


if __name__ == "__main__":
    main(*sys.argv[1:])
