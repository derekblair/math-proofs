"""Small independent mirrors of numbered join branches and subset probes."""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations, product
from pathlib import Path

spec = spec_from_file_location("signed", Path(__file__).with_name("urm-signed-count-replay.py"))
signed = module_from_spec(spec)
spec.loader.exec_module(signed)
core = signed.K


def least(row):
    """Enumerate private labels and edge IDs, minimizing orientations and rank slots."""
    bag, edges = row
    names = sorted({x for e in edges for x in e[:2] if x < 0})
    values = sorted(signed.values(bag, edges))
    shift = {x: i for i, x in enumerate(values)}
    verts = tuple((shift.get(x, -1), d) for x, d in bag)

    def candidates():
        for perm in permutations(range(len(bag), len(bag) + len(names))):
            f = dict(zip(names, perm))
            for order in permutations(edges):
                ends = tuple(tuple(sorted((f.get(x, x), f.get(y, y)))) for x, y, _, _ in order)
                yield ends, tuple(1 - e[3] for e in order), tuple(shift[e[2]] for e in order)

    def label(x):
        return x if x < len(bag) else len(bag) - 1 - x

    ends, flags, ranks = min(candidates())
    return verts, tuple((label(x), label(y), r, 1 - f)
                        for (x, y), f, r in zip(ends, flags, ranks))


def all_codes(left, right):
    """Translate the older two-chain enumerator to token-count codes."""
    lv, le = left
    rv, re = right
    if any((x < 0) != (y < 0) or d + e > 1
           for (x, d), (y, e) in zip(lv, rv)):
        return
    for a, b in core.all_merges(core.ranks(*left), core.ranks(*right)):
        if any(x >= 0 and a[x] != b[y] for (x, _), (y, _) in zip(lv, rv)):
            continue
        values = [a[x] for x, _ in lv if x >= 0]
        values.extend(a[r] for _, _, r, _ in le)
        values.extend(b[r] for _, _, r, _ in re)
        yield tuple(sum(y < x for y in values) for x in values)


def join_codes(left, right):
    """Insert each live token once. Check the child tables on every prefix."""
    lv, le = left
    rv, re = right
    if any((x < 0) != (y < 0) or d + e > 1
           for (x, d), (y, e) in zip(lv, rv)):
        return
    pins = [(x, y) for (x, _), (y, _) in zip(lv, rv) if x >= 0]
    pins.extend((x, None) for _, _, x, _ in le)
    pins.extend((None, y) for _, _, y, _ in re)

    def extend(prefix):
        i = len(prefix)
        if i == len(pins):
            # The code counts all smaller tokens, including multiplicities.
            yield tuple(sum(y < x for y in prefix) for x in prefix)
            return
        for new in range(2 * (1 + max(prefix, default=-1)) + 1):
            old = tuple(2 * x + 1 for x in prefix)
            if all((p <= q) == (x <= new) and (q <= p) == (new <= x)
                   for x, pair in zip(old, pins) for p, q in zip(pair, pins[i])
                   if p is not None and q is not None):
                order = sorted(set(old) | {new})
                yield from extend(tuple(order.index(x) for x in (*old, new)))

    yield from extend(())


def scan(vertices, occurrences):
    """Boolean cuts separate disconnected endpoints. Use stable occurrence IDs."""
    cuts = [dict(zip(vertices, colors)) for colors in product((0, 1), repeat=len(vertices))]
    tree = {}
    for i in sorted(occurrences, key=lambda j: occurrences[j][2:], reverse=True):
        u, v, rank, flag = occurrences[i]
        remaining = [c for c in cuts if c[u] == c[v]]
        if len(remaining) < len(cuts):
            cuts = remaining
            tree[i] = u, v, rank, flag
        elif not flag:
            return None
    return tree


def contract(vertices, terminals, tree, stats):
    while True:
        for x in sorted(vertices - terminals):
            incident = [i for i, e in tree.items() if x in e[:2]]
            if len(incident) <= 2:
                break
        else:
            return
        vertices.remove(x)
        stats["contractions" if incident else "isolated"] += 1
        if not incident:
            continue
        i = max(incident, key=lambda j: (tree[j][2:], j))
        u, v, _, _ = tree.pop(i)
        y = u if x == v else v
        for j in incident:
            if j != i:
                u, v, r, f = tree[j]
                tree[j] = (y if u == x else u, y if v == x else v, r, f)


def branch(left, right, code, stats):
    lv, le = left
    rv, re = right
    live = {i for i, (r, _) in enumerate(lv) if r >= 0}
    values = iter(code)
    bag = [(next(values), d + e) if i in live else (-1, 0)
           for i, ((_, d), (_, e)) in enumerate(zip(lv, rv))]
    vertices = set(range(len(lv)))
    edges = {}
    for side in (le, re):
        private = {}
        for u, v, _, f in side:
            for x in (u, v):
                if x < 0 and x not in private:
                    private[x] = len(vertices)
                    vertices.add(private[x])
            edges[len(edges)] = private.get(u, u), private.get(v, v), next(values), f
    assert next(values, None) is None
    tree = scan(sorted(vertices), edges)
    if tree is None:
        stats["rejected"] += 1
        return None
    kept = {x for x, _ in bag if x >= 0} | {x for _, _, x, _ in tree.values()}
    contract(vertices, live, tree, stats)
    assert len(tree) <= len(vertices) <= 3 * len(live)
    seen = {x for x, _ in bag if x >= 0} | {x for _, _, x, _ in tree.values()}
    sign = (-1)**len(set(code) - seen)
    assert seen <= kept <= set(code)
    assert sign == (-1)**len(set(code) - kept) * (-1)**len(kept - seen)
    stats["negative"] += sign < 0
    ranks = {x: i for i, x in enumerate(sorted(seen))}
    verts = tuple((ranks.get(x, -1), d) for x, d in bag)
    # Translate ID conventions only after recompression.
    ghosts = sorted(vertices - live)

    def label(order):
        named = dict(zip(ghosts, order))
        return tuple(sorted((*sorted((named.get(u, u), named.get(v, v))), ranks[r], f)
                            for u, v, r, f in tree.values()))

    seg = min(label(p) for p in permutations(range(-len(ghosts), 0)))
    return (verts, seg), sign


def audit_join(rows, stats):
    canonical = []
    for row in rows:
        v, e = row
        # Change anonymous names, reverse orientations and IDs, and move all live ranks.
        rename = lambda x: -10 - x if x < 0 else x
        other = (tuple((2 * x + 1, d) for x, d in v),
                 tuple((rename(y), rename(x), 2 * r + 1, f) for x, y, r, f in reversed(e)))
        rep = least(row)
        assert rep == least(rep) == least(other)
        canonical.append(rep)
        stats["presentations"] += 1
    for left, right in product(canonical, repeat=2):
        stats["pairs"] += 1
        codes = list(join_codes(left, right))
        assert len(set(codes)) == len(codes)
        assert Counter(codes) == Counter(all_codes(left, right))
        bag = tuple(range(len(left[0])))
        reference = signed.join(bag, {left: (0, (1,))}, {right: (0, (1,))})
        actual = Counter()
        for code in codes:
            stats["codes"] += 1
            out = branch(left, right, code, stats)
            if out is not None:
                key, sign = out
                actual[key] += sign
        assert dict(actual) == {key: p[0] for key, (_, p) in reference.items()}, (left, right)


def subsets(edges):
    for k in range(len(edges) + 1):
        yield from map(frozenset, combinations(edges, k))


def check_indices(edges, family, required, allowed, stats):
    """Condition the same fixed family, also visiting a duplicate decision."""
    decisions = (*edges, *edges[:1])

    def count(r, a):
        return sum(r <= m <= a for m in family)

    for i, m in enumerate(sorted(family, key=lambda x: tuple(e in x for e in decisions))):
        r, a, rank = required, allowed, 0
        for e in decisions:
            if e in m:
                rank += count(r, a - {e})
                r = r | {e}
            else:
                a = a - {e}
        assert rank == i and r == m
        r, a = required, allowed
        for e in decisions:
            without = count(r, a - {e})
            if rank < without:
                a = a - {e}
            else:
                rank -= without
                r = r | {e}
        assert rank == 0 and r == m
        stats["indices"] += 1


def audit_probe(edges, stats):
    """Use the Python optimizer for unit probes, and literal perfect matchings as truth."""
    allowed = frozenset(edges)
    truth = {m for m in core.matchings(edges) if core.unique_matching(edges, m)}

    @lru_cache(None)
    def solve(weights):
        return core.solve(4, dict(zip(edges, weights)), range(4))[0]

    accepted = set()
    for m in subsets(edges):
        stats["probes"] += 1
        if solve(tuple(int(e in m) for e in edges)) == len(m):
            accepted.add(m)
    assert accepted == truth
    for d in (0, 1):
        weights = {e: d * (-7, 0, 2**100, 3)[i % 4] for i, e in enumerate(edges)}
        for req in subsets(edges):
            bonus = 1 + 2 * sum(map(abs, weights.values()))
            boosted = tuple(weights[e] + (e in req) * bonus for e in edges)
            top = solve(boosted)
            actual = {m for m in accepted if req <= m and
                      sum(w for w, e in zip(boosted, edges) if e in m) == top}
            scores = {m: sum(weights[e] for e in m) for m in truth if req <= m}
            best = max(scores.values(), default=None)
            assert actual == {m for m in scores if scores[m] == best}
            stats["masks"] += 1
            stats["infeasible"] += not actual
            check_indices(edges, actual, req, allowed, stats)


def main():
    stats = Counter()
    audit_join([((), ())], stats)
    rows = set()
    for v in product([(-1, 0), (0, 0), (0, 1), (1, 0), (1, 1)], repeat=2):
        rows.add(core.compress((0, 1), v, []))
        for r in range(1 + min(x for x, _ in v)):
            for f in (0, 1):
                rows.add(core.compress((0, 1), v, [(0, 1, r, f)]))
    audit_join(sorted(rows), stats)
    stars = [core.compress((0, 1, 2), ((2, 0),) * 3,
                           [(i, -1, r, f) for i, r in enumerate(rs)])
             for rs in ((0, 1, 2), (1, 1, 1), (2, 1, 0)) for f in (0, 1)]
    audit_join(stars, stats)
    double = [(0, -1), (1, -1), (-1, -2), (2, -2), (3, -2)]
    audit_join([(((1, 0),) * 4, tuple((x, y, int(x >= 0), f) for x, y in double))
                for f in (0, 1)], stats)
    for edges in subsets(tuple(combinations(range(4), 2))):
        audit_probe(sorted(edges), stats)
    print(stats)


if __name__ == "__main__":
    main()
