"""Recover both optima from a strict matrix, using only graph decision bits.

The recovered tape itself drives the jump DP. No elimination order, profile
witness, or optimal score is supplied to either search. Independent
permutation minima and all three verdict bits are checked after recovery.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from jump_automatic_replay import closure, dp, realize
from jump_probe_cost_replay import probe
from jump_profiles_replay import covers, orders, rename
from jump_solution_replay import inspect_list, reference, report_bit
from jump_width_completion_replay import accepts, complete, exact_width, extract
from jump_width_profiles_replay import decide
from jump_width_machine_replay import local


def on_tape(n, order, arcs, tape):
    """Introduce each directed cover in the first record containing its ends."""
    pending = set(arcs)
    stack = []
    unit = 1 << (n*n)
    for leaf, bag in tape:
        if leaf:
            table = dp["align"]((), bag, {((), (), ()): (0, frozenset())})
        else:
            right, b = stack.pop()
            left, a = stack.pop()
            table = dp["join"](dp["align"](left, bag, a), dp["align"](right, bag, b))
        for x, y in sorted(pending):
            if x in bag and y in bag:
                weight = unit + (1 << (n*x + y))
                table = dp["edge_step"](table, bag, x, y, weight)
                pending.remove((x, y))
        stack.append((bag, table))
    (root, table), = stack
    assert not pending and not root
    score, witness = table[(), (), ()]
    bumps, bits = divmod(score, unit)
    chosen = {(i, j) for i, j in product(range(n), repeat=2) if bits >> (n*i+j) & 1}
    assert chosen == witness and len(chosen) == bumps
    word = tuple(realize(n, order, arcs, chosen))
    assert set(zip(word, word[1:])) & order == chosen
    return max(0, n-1) - bumps, word


def joint(n, order, ask):
    """Scan from budget zero, complete by pair trials and read one postorder."""
    arcs = covers(n, order)
    edges = frozenset((min(x, y), max(x, y)) for x, y in arcs)
    missing = [p for p in combinations(range(n), 2) if p not in edges]
    w, filled, calls = complete(frozenset(range(n)), edges, missing, ask)
    assert calls == w + 1 + len(missing)
    tape = extract(range(n), edges, filled)
    graph = edges | {(y, x) for x, y in edges}
    t = next(i for i in range(n+1) if probe(n, graph, i)[0])
    return on_tape(n, order, arcs, tape), (t, w, tape)


def extensions(n, order):
    """Literal reference using only the input comparisons."""
    for word in permutations(range(n)):
        pos = {x: i for i, x in enumerate(word)}
        if all(pos[x] < pos[y] for x, y in order):
            bumps = [(x, y) for x, y in zip(word, word[1:]) if (x, y) in order]
            tag = sum(1 << (n*x+y) for x, y in bumps)
            yield max(0, n-1) - len(bumps), tag, word


def width_review(n, edges, first, claimed, valid):
    """One strict query, with the true first probe supplied by the review."""
    k = max(2, claimed-1) if claimed <= 5*(first+1) else 2
    assert 2 <= k <= 5*(first+1)
    yes = query(n, edges, k)
    small = claimed <= local(n, edges)
    return valid and (small or (claimed >= 3 and not yes))


def replay(n, order, stats):
    trials = []

    def ask(vertices, edges, k):
        assert vertices == frozenset(range(n))
        answer = query(n, edges, k)
        trials.append((vertices, edges, k, answer))
        return answer

    (j, word), (t, w, tape) = joint(n, order, ask)
    # Cross-check even a wrong reply that would leave the final optima intact.
    for vertices, edges, k, answer in trials:
        assert accepts(vertices, edges, k) == answer
    # Compute the two optimal values independently of the producer.
    edges = frozenset(dp["hasse"](n, order))
    assert closure(n, edges) == order
    assert reference(n, edges, tape) == w == exact_width(n, edges)
    assert len(tape) == 2*n+1
    candidates = list(extensions(n, order))
    best = min(count for count, _, _ in candidates)
    tags = [tag for count, tag, _ in candidates if count == best]
    assert (j, max(tags), word) in candidates and j == best
    rows = [[(x, y) in order for y in range(n)] for x in range(n)]

    graph = edges | {(b, a) for a, b in edges}
    first = next(i for i in range(n+1) if probe(n, graph, i)[0])
    assert first <= w
    simple = frozenset((min(x, y), max(x, y)) for x, y in edges)

    def verdict(count, listing, guess, width, records):
        good = (inspect_list(rows, count, listing)
                and report_bit(n, edges, guess, width, records))
        third = width_review(n, simple, first, width, good)
        assert third == (good and width == w)
        stats["reviews"] += 1
        return good, good and count == best, third

    assert verdict(j, word, t, w, tape) == (True, True, True)
    assert verdict(j+1, word, t, w, tape) == (False, False, False)
    assert verdict(j, word, t, w, tape[:-1]) == (False, False, False)
    assert verdict(j, word, t, w+1, tape) == (False, False, False)
    assert verdict(j, word, t+1, w, tape) == (False, False, False)
    assert verdict(j, word, 10**6, 10**6, tape) == (False, False, False)
    worse, _, other = max(candidates)
    if worse > j:
        assert verdict(worse, other, t, w, tape) == (True, False, True)
        stats["suboptimal lists"] += 1
    # Passing both checks alone does not certify least width.
    if w < n-1 <= 5*(t+1):
        assert verdict(j, word, t, n-1, [(True, tuple(range(n)))]) == (True, True, False)
        stats["wider passing trees"] += 1
    calls = [(k, answer) for _, _, k, answer in trials]
    assert calls[:w+1] == [(k, False) for k in range(w)] + [(w, True)]
    assert all(k == w for k, _ in calls[w+1:])
    stats["orders"] += 1
    stats["queries"] += len(calls)
    stats["failed budgets"] += w
    stats["rejected insertions"] += sum(not yes for _, yes in calls[w+1:])
    stats["records"] += len(tape)
    stats["extensions"] += len(candidates)
    stats["ties"] += len(tags) > 1
    stats["distinct optimal sets"] += len(set(tags)) > 1
    stats["noncovers"] += len(order) > len(edges)
    stats["positive guesses"] += t > 0
    return j, w


# Cache repeated Boolean questions across the finite suite only.
counts = Counter()


@cache
def query(n, edges, k):
    return decide(n, edges, k, stats=counts)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    small = Counter()
    for n in range(6):
        labelled = {rename(r, p) for r in orders(n) for p in permutations(range(n))}
        for order in sorted(labelled, key=sorted):
            replay(n, order, small)
    assert small["orders"] == 4474
    assert all(small[k] for k in ("suboptimal lists", "wider passing trees",
                                  "rejected insertions", "distinct optimal sets", "noncovers"))
    print("all labelled orders through five", dict(sorted(small.items())))
    six = Counter()
    for order in orders(6):
        replay(6, order, six)
    assert six["orders"] == 4824
    print("naturally numbered orders on six", dict(sorted(six.items())))
    paired = Counter()
    path = [(i, i+1) for i in range(5)]
    fence = [(x, y) if x % 2 else (y, x) for x, y in path]
    assert replay(6, closure(6, path), paired) == (0, 1)
    assert replay(6, closure(6, fence), paired) == (2, 1)
    assert replay(6, frozenset((0, i) for i in range(1, 6)), paired) == (4, 1)
    assert replay(6, frozenset(product(range(3), range(3, 6))), paired) == (4, 3)
    assert replay(7, frozenset(product(range(3), range(3, 7))), paired) == (5, 3)
    assert paired["positive guesses"]
    print("paired controls and failed guess", dict(sorted(paired.items())))
    print("distinct graph decisions", query.cache_info().misses, dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
