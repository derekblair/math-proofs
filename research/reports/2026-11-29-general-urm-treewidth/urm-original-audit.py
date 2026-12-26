"""Restore original forest decisions and check forced history lists.

The forest pass keeps original occurrence IDs, even on suppressed paths.
It checks the full certificate without rerunning Kruskal on the full graph.
The history pass uses the existing Python numbered model separately.
"""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

from urm_nice import normalize

spec = spec_from_file_location("profiles", Path(__file__).with_name("urm-profile-audit.py"))
profiles = module_from_spec(spec)
spec.loader.exec_module(profiles)
slots = profiles.slots


def connected(pairs, x, y):
    seen = {x}
    edges = list(pairs)
    while True:
        before = len(seen)
        for a, b in edges:
            if a in seen or b in seen:
                seen.update((a, b))
        if len(seen) == before:
            return y in seen


def thin(pairs, terminals, score, reverse):
    """Prune and suppress, with opposite vertex and tied edge orders."""
    tree = dict(pairs)
    choose = max if reverse else min
    while True:
        incident = {}
        for e, pair in tree.items():
            for v in pair:
                if v not in terminals:
                    incident.setdefault(v, []).append(e)
        free = [v for v, es in incident.items() if len(es) <= 2]
        if not free:
            return tree
        v = choose(free)
        es = incident[v]
        best = max(map(score, es))
        e = choose(i for i in es if score(i) == best)
        neighbor, = set(tree.pop(e)) - {v}
        for i in es:
            if i != e:
                tree[i] = tuple(sorted(neighbor if x == v else x for x in tree[i]))
                assert tree[i][0] != tree[i][1]


def restore(program, matching, ranks, stats, reverse):
    """Scan the reduced inputs and lift each decision by original edge name."""
    def score(e):
        return min(ranks[x] for x in e), e not in matching

    pending = {}
    for index, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        live, hidden, pairs = set(), set(), {}
        for edges, old, reduced in children:
            assert not live.intersection(edges)
            live.update(edges)
            hidden.update(old - reduced.keys())
            pairs.update(reduced)
        if node.edge and all(x in ranks for x in node.edge):
            live.add(node.edge)
            pairs[node.edge] = node.edge
        if len(children) == 2:
            stats["join_scans"] += 1
            stats["parallel"] += len(pairs) - len(set(pairs.values()))
        # Deterministic occurrence order, including on a rejected branch.
        chosen = {}
        for e in sorted(sorted(pairs, reverse=reverse), key=score, reverse=True):
            if not connected(chosen.values(), *pairs[e]):
                chosen[e] = pairs[e]
        tree = hidden | chosen.keys()
        assert tree <= live and tree.intersection(pairs) == chosen.keys()
        # Full forest and threshold spanning, on original endpoints.
        for e in tree:
            assert not connected(tree - {e}, *e)
        for e in live - tree:
            assert connected((i for i in tree if score(i) >= score(e)), *e)
        good = not ((live & matching) - tree)
        assert good == slots.reference.safe(live, live & matching, ranks)
        assert good == (not ((pairs.keys() & matching) - chosen.keys()))
        stats["full_certificates"] += 1
        stats["copied"] += len(pairs)
        stats["restored"] += len(hidden)
        stats["omitted_segments"] += sum(pairs[e] != e for e in pairs.keys() - chosen.keys())
        if not good:
            stats["rejections"] += 1
            return False
        # Compare recompressing the accepted summary with independently
        # reducing the lifted full tree. Tied minima can change the name.
        small = thin(chosen, node.bag, score, reverse)
        full = thin({e: e for e in tree}, node.bag, score, not reverse)
        assert Counter((uv, score(e)) for e, uv in small.items()) == Counter(
            (uv, score(e)) for e, uv in full.items())
        stats["renamed"] += small.keys() != full.keys()
        stats["recompressed"] += 1
        pending[index] = live, tree, small
    return True


def histories(program, width, maps, req, allow, guide=None):
    """List the full trace and all profiles without intermediate aggregation."""
    pending, scans = {}, Counter()
    for i, node in enumerate(program):
        children = [pending.pop(j) for j in node.children]
        piece = set().union(*(es for es, _ in children))
        if node.edge:
            piece.add(node.edge)
        runs = []
        for entries in product(*(runs for _, runs in children)):
            past = tuple(history for history, _ in entries)
            data = [v for _, v in entries]
            local = frozenset().union(*(m for _, m, _ in data))
            for step, row, masks in profiles.local(i, node, maps, data, width, req, allow, scans):
                if guide is not None:
                    if len(children) == 1 and not node.edge:
                        j, = node.children
                        added = maps[i].keys() - maps[j].keys()
                        if added and bool(step) != (next(iter(added)) in guide):
                            continue
                    for x, pos in maps[i].items():
                        assert (row[0][pos][0] >= 0) == (x in guide)
                m = local | {node.edge} if node.edge and step else local
                assert masks and (guide is None or m == req & piece)
                runs.append(((past, step), (row, m, tuple(masks))))
        pending[i] = piece, runs
    return runs


def check(n, edges, bags, parents, stats):
    program = normalize(n, edges, bags, parents)
    width = max(1, max(len(node.bag) for node in program))
    maps = profiles.fiber.schedule(program, width)
    all_runs = histories(program, width, maps, set(), set(edges))
    partition = Counter()
    for m in slots.core.matchings(edges):
        forced = histories(program, width, maps, m, m)
        guided = histories(program, width, maps, m, m, set().union(*m))
        assert forced == guided
        partition.update(guided)
        stats["forced"] += 1
        direct = Counter()
        for ranks in slots.reference.assignments((), m):
            ok = slots.reference.safe(edges, m, ranks)
            for reverse in (False, True):
                assert restore(program, m, ranks, stats, reverse) == ok
            if ok:
                direct[len(set(ranks.values()))] += 1
        observed = Counter(len(mask) for _, (_, _, masks) in guided for mask in masks)
        assert observed == direct
        stats["positions"] += direct.total()
    assert partition == Counter(all_runs)
    for req, ban in [(edges[:1], edges[1:2]), (edges[:1], edges[:1]), ([], edges[-1:])]:
        restricted = histories(program, width, maps, set(req), set(edges) - set(ban))
        assert Counter(restricted) == Counter(
            x for x in all_runs if set(req) <= x[1][1] and not set(ban) & x[1][1])
        stats["mask_comparisons"] += 1
    stats["graphs"] += 1
    stats["histories"] += len(all_runs)


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)],
                 [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(max(max(b) for b in bags)+1, edges, bags, [None]+[0]*(len(bags)-1), stats)
    for args in [
        (0, [], [()], [None]),
        (6, [(0, 2), (1, 2), (2, 3), (0, 4), (1, 4), (4, 5), (0, 1)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0]),
        (6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
         [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0]),
        (6, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5), (3, 5)],
         [(2, 3), (0, 1, 2), (3, 4, 5)], [None, 0, 0]),
        (8, [(2*i, 2*i+1) for i in range(4)],
         [(), (0, 1), (2, 3), (4, 5), (6, 7)], [None, 0, 0, 0, 0]),
    ]:
        check(*args, stats)
    assert all(stats[k] for k in ["rejections", "omitted_segments", "renamed", "parallel"])
    print(stats)


if __name__ == "__main__":
    main()
