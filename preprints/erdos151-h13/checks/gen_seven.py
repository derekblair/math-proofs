"""Generate selected groups of (7,19,37) with the ordinary leaf and cover checks.

Run python3 -IB gen_seven.py OUTPUT_DIRECTORY. The input is in representative
order for this slice only. Each group fixes a row of length seven and the
multiset of labels with at least three marks. All other rows have length six.
"""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_cover as cover
import gen_leaves as leaves


def main(target):
    target.mkdir(parents=True, exist_ok=True)
    counts = (7, 19, 37)
    data = json.loads((HERE / "seven_groups.json").read_text())
    items = [leaves.build(entry, counts) for entry in data]
    assert len(items) <= cover.PER
    assert not any(k == ("total",) and not neg for _, _, es in items for k, neg, _ in es)
    name = "RamseyBase131T3M000"
    leaves.emit_module(target / f"{name}.lean", name, 3, 0, items, f" {counts}")
    print(name, len(items), "representatives,", sum(len(es) for _, _, es in items), "rows")
    for j in (2, 5):
        v = cover.sorted_vectors(19)[j]
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data) if tuple(g) == v]
        patterns = [[(0, 1, 2)] * 2]
        if j == 5:
            patterns.append([(0, 1, 2, 3)])
        cases = [([6 + (a == i) for a in cover.MARKS], ts) for ts in patterns for i in cover.MARKS]
        text, n = cover.module(3, j, v, reps, cases=cases, counts=counts)
        name = f"RamseyCover131T3V{j:02d}"
        (target / f"{name}.lean").write_text(text)
        print(name, len(cases), "groups,", n, "profiles")


def distinct(target):
    """The two orders of masks 7 and 11 share a table of representatives."""
    counts = (7, 19, 37)
    data = json.loads((HERE / "seven_distinct.json").read_text())
    items = [leaves.build(entry, counts) for entry in data]
    assert not any(k == ("total",) and not neg for _, _, es in items for k, neg, _ in es)
    # Keep the original slice in module zero.
    for offset in range(0, len(items), cover.PER):
        start = cover.PER + offset
        name = f"RamseyBase131T3M{start // cover.PER:03d}"
        part = items[offset:offset + cover.PER]
        leaves.emit_module(target / f"{name}.lean", name, 3, start, part, f" {counts}")
        print(name, len(part), "representatives,", sum(len(es) for _, _, es in part), "rows")
    labels = [(0, 1, 2), (0, 1, 3)]
    cases = [([6 + (a == i) for a in cover.MARKS], ts)
             for ts in (labels, labels[::-1]) for i in cover.MARKS]
    for j, v in enumerate(cover.sorted_vectors(19)):
        reps = [(i, labs, leaf) for i, (g, labs, leaf) in enumerate(data, cover.PER) if tuple(g) == v]
        if reps:
            text, n = cover.module(3, j, v, reps, cases=cases, counts=counts, suffix="_distinct")
            name = f"RamseyCover131T3V{j:02d}Distinct"
            (target / f"{name}.lean").write_text(text)
            print(name, len(cases), "groups,", n, "ordered profiles")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
    distinct(Path(sys.argv[1]))
