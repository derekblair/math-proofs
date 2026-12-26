"""Replay the 73-edge family by induced independence numbers and exact slots."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budget_rows import load, FAMILY
from cut_replay import induced, search
from packed_replay import check


def recover():
    found = {}
    for q, c in [(20, 44), (19, 37), (18, 30), (19, 38)]:
        d = 25-q
        t = 73-d-c
        count = empty = 0
        for name, g in load(q, c).items():
            rows = sorted(search(g, 6, d, t))
            induced.cache_clear()
            assert name not in found
            found[name] = (g, d, t, rows)
            count += len(rows)
            empty += not rows
        print(q, c, 'empty', empty, 'numberings', count, flush=True)
    return found


def replay(found):
    text = (FAMILY/'RamseyPackTwentySix.lean').read_text()
    graphs = {name: tuple(map(int, row.split(','))) for name, row in re.findall(
        r'def (mask26_73_\d+) : List ℕ := \[([\d, ]+)\]', text)}
    names = re.search(r'def family26_73 : Family :=\s*\[([^\]]+)\]', text)[1]
    group = [graphs[name.strip()] for name in names.split(',')]
    codes = {s: [int(c) for c in ns.split(',') if c] for s, ns in re.findall(
        r'def (codes[\d_]+) : List ℕ :=\s*\[([\d,\s]*)\]', text)}
    jobs = re.findall(r': verify (\w+) 6 (\d+) (\d+) 26 family26_73 (\w+) = true', text)
    assert len(jobs) == len(codes) == len(found) == 444
    assert {j[-1] for j in jobs} == set(codes) and {j[0] for j in jobs} == set(found)
    images = set()
    count = 0
    for name, deg, total, key in jobs:
        g, d, t, lists = found[name]
        assert (int(deg), int(total)) == (d, t)
        for rows, code in zip(lists, codes[key], strict=True):
            images.add(check(g, rows, 26, group, code))
            count += 1
    assert len(images) == len(group) and images == set(group)
    print('searches', len(jobs), 'numberings', count, 'targets', len(images))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    replay(recover())
