"""Small end-to-end trials of search, routed tables and jump output.

Reuse the note's local preorder operations and literal extension enumerator.
Build the binary schedule by terminal splits. A leaf receives only its routed
arcs. Recover a vertex list from the low score bits by stable partitions.
"""

from itertools import combinations
from pathlib import Path
from runpy import run_path

from jump_probe_cost_replay import probe
from jump_schedule_search_replay import split

dp = run_path(str(Path(__file__).with_name("jump-dp-replay.py")))


def closure(n, edges):
    result = set(edges)
    for v in range(n):
        result |= {(a, b) for a in range(n) for b in range(n)
                   if (a, v) in result and (v, b) in result}
    return result


def realize(n, order, covers, chosen):
    vertices = list(range(n))
    links = covers | {(b, a) for a, b in chosen} | {(i, i) for i in vertices}
    for tests in (order, closure(n, links)):
        for a in range(n):
            vertices.sort(key=lambda x: (x, a) not in tests)
    return vertices


def run(n, order, weights):
    covers = set(weights)
    graph = covers | {(b, a) for a, b in covers}
    t = next(i for i in range(n+1) if probe(n, graph, i)[0])
    k = t + 1
    tagged = {(a, b): (w << (n*n)) + (1 << (n*a + b))
              for (a, b), w in weights.items()}
    work = [("visit", set(range(n)), set(), covers)]
    results, seen = [], set()
    forks = steps = 0
    for _ in range(3*n+1):
        if not work:
            continue
        steps += 1
        job = work.pop()
        if job[0] == "join":
            _, bag = job
            right_bag, right = results.pop()
            left_bag, left = results.pop()
            results.append((bag, dp["join"](dp["align"](left_bag, bag, left),
                                             dp["align"](right_bag, bag, right))))
            continue
        _, region, boundary, routed = job
        assert all(a in region and b in region for a, b in routed)
        if len(region) <= 5*k+1:
            bag = tuple(sorted(region))
            table = dp["align"]((), bag, {((), (), ()): (0, frozenset())})
            assert seen.isdisjoint(routed)
            seen |= routed
            for a, b in sorted(routed):
                table = dp["edge_step"](table, bag, a, b, tagged[a, b])
            results.append((bag, table))
            continue
        forks += 1
        marks = boundary | set(sorted(region-boundary)[:4*k+1-len(boundary)])
        sep, left, right = split(graph, region, marks, k)
        bag = sep | marks
        left, right = left | sep, right | sep
        sent = {(a, b) for a, b in routed if a in left and b in left}
        work.extend([("join", tuple(sorted(bag))),
                     ("visit", right, right & bag, routed-sent),
                     ("visit", left, left & bag, sent)])
    assert not work and steps == 3*forks+1 and seen == covers
    (_, table), = results
    score, witness = max(table.values(), key=lambda pair: pair[0])
    chosen = {(a, b) for a in range(n) for b in range(n) if score >> (n*a+b) & 1}
    assert chosen == witness
    v = realize(n, order, covers, chosen)
    assert sorted(v) == list(range(n)) and all(v.index(a) < v.index(b) for a, b in order)
    actual = set(zip(v, v[1:])) & order
    assert chosen == actual
    assert score == dp["brute"](n, tagged)[0]
    assert score >> (n*n) == sum(weights[e] for e in actual)
    jumps = max(0, n - 1) - len(actual)
    if all(w == 1 for w in weights.values()):
        assert jumps == max(0, n - 1) - dp["brute"](n, weights)[0]
    return t, forks


def instances():
    for n in range(5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            yield n, [e for i, e in enumerate(edges) if mask >> i & 1]
    yield 7, [(i, j) for i in range(3) for j in range(3, 7)]
    for n in (7, 8, 10):
        yield n, [(i+1, i) for i in range(n-1)]
        yield n, [(i, i+1) if i % 2 else (i+1, i) for i in range(n-1)]
    yield 8, [(0, i) for i in range(1, 8)]


if __name__ == "__main__":
    cases = later = forks = 0
    for n, edges in instances():
        order = closure(n, edges)
        covers = dp["hasse"](n, order)
        for weights in (dict.fromkeys(covers, 1),
                        {e: (0 if i % 3 == 0 else 2**100+i) for i, e in enumerate(covers)}):
            t, f = run(n, order, weights)
            cases += 1
            later += int(t > 0)
            forks += f
    assert later and forks
    print(f"{cases} runs against literal extensions, {later} after a failed guess, "
          f"{forks} routed forks")
