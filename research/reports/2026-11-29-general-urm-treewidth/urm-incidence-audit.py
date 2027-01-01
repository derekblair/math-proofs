"""Follow the numbered occurrence order and independently reduce its fixed lift.

At each accepted cell find the two bijections to the canonical Python row.
Use the recovered original names at the *next* scan, even when the two
contractions leave different minimum-score occurrences on a segment.
"""
from collections import Counter, defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, permutations
from pathlib import Path
from typing import NamedTuple

from urm_nice import normalize

spec = spec_from_file_location("fiber", Path(__file__).with_name("urm-fiber-audit.py"))
fiber = module_from_spec(spec)
spec.loader.exec_module(fiber)
slots = fiber.slots


class Source(NamedTuple):
    tree: frozenset       # original pairs, including previously contracted ones
    paths: dict           # original minimum occurrence -> original segment ends
    private: dict         # negative private slot -> original vertex
    ordered: tuple        # minimum occurrences in row order


def key(bag, matching, ranks):
    active = set(bag).union(*matching) & ranks.keys()
    levels = sorted({ranks[x] for x in active})
    return matching, tuple(sorted((x, levels.index(ranks[x])) for x in active))


def core_paths(tree, terminals, score):
    """Peel all private leaves. Walk each maximal segment exactly once."""
    adj = defaultdict(set)
    for a, b in tree:
        adj[a].add(b)
        adj[b].add(a)
    todo = [x for x in adj if x not in terminals and len(adj[x]) <= 1]
    while todo:
        x = todo.pop()
        for y in adj.pop(x):
            adj[y].remove(x)
            if y not in terminals and len(adj[y]) == 1:
                todo.append(y)
    nodes = terminals | {x for x in adj if len(adj[x]) >= 3}
    paths = {}
    for x in nodes:
        for y in adj[x]:
            prev = x
            edges = [tuple(sorted((x, y)))]
            while y not in nodes:
                z, = adj[y] - {prev}
                edges.append(tuple(sorted((y, z))))
                prev, y = y, z
            if x < y:
                i = min(edges, key=lambda e: (score(e), e))
                assert i not in paths
                paths[i] = x, y
    return nodes, paths


def readback(row, pins, slots_to_orig, paths, score):
    """Search only private permutations. A forest forces the edge map."""
    expected = {(a, b, *score(e)): e for e, (a, b) in paths.items()}
    assert len(expected) == len(paths) == len(row[1])
    private = set().union(*paths.values()) - set(slots_to_orig.values())
    for names in permutations(sorted(private)):
        priv = {-1-i: v for i, v in enumerate(names)}
        decode = slots_to_orig | priv
        actual = [(*sorted((decode[x], decode[y])), pins[r], flag) for x, y, r, flag in row[1]]
        if set(expected) == set(actual):
            return priv, tuple(expected[a] for a in actual)
    raise AssertionError((row, pins, slots_to_orig, expected))


def check_cell(program, i, width, maps, sources, piece, matching, ranks, stats):
    def score(e):
        return min(ranks[v] for v in e), int(e not in matching)

    node = program[i]
    terminals = set(node.bag) & ranks.keys()
    decode = {maps[i][v]: v for v in terminals}
    hidden, ids, numbered = set(), [], {}
    next_slot = width
    for j, (edges, cells) in zip(node.children, sources):
        child = cells.get(key(program[j].bag, matching & edges, ranks))
        if child is None:
            assert not slots.reference.safe(piece, matching, ranks)
            stats["rejected_before_scan"] += 1
            return
        hidden.update(child.tree - child.paths.keys())
        for pos in sorted(child.private, reverse=True):
            decode[next_slot] = child.private[pos]
            next_slot += 1
        # The old slot of a forgotten vertex becomes the final private slot.
        for v in (set(program[j].bag) - set(node.bag)) & ranks.keys():
            decode[next_slot] = v
            next_slot += 1
        encode = {v: pos for pos, v in decode.items()}
        assert len(encode) == len(decode)
        for e in child.ordered:
            x, y = child.paths[e]
            numbered[len(ids)] = encode[x], encode[y], *score(e)
            ids.append(e)
    if node.edge and set(node.edge) <= terminals:
        x, y = node.edge
        numbered[len(ids)] = maps[i][x], maps[i][y], *score(node.edge)
        ids.append(node.edge)
        stats["active_edge"] += 1
    if len(sources) == 2:
        stats["joins"] += 1
        stats["parallel"] += len(ids) - len({frozenset(e[:2]) for e in numbered.values()})
    vertices = set(range(width)) | set(decode)
    assert len(ids) == len(set(ids)) and not hidden.intersection(ids)
    chosen = slots.mirror.scan(sorted(vertices), numbered)
    assert (chosen is not None) == slots.reference.safe(piece, matching, ranks)
    if chosen is None:
        stats["scan_rejects"] += 1
        return
    tree = frozenset(hidden | {ids[j] for j in chosen})
    assert tree <= piece and matching <= tree
    assert tree.intersection(ids) == {ids[j] for j in chosen}
    stats["restored"] += len(hidden)
    stats["opened"] += sum(ids[j] != tuple(sorted((decode[x], decode[y])))
                           for j, (x, y, _, _) in numbered.items() if j not in chosen)
    # A dropped original edge must have a path at its own threshold.
    adj = defaultdict(list)
    for x, y in tree:
        adj[x].append((y, (x, y)))
        adj[y].append((x, (x, y)))
    for e in piece:
        x, y = e
        if x not in ranks or y not in ranks:
            continue
        seen, todo = {x}, [x]
        while todo:
            for v, edge in adj[todo.pop()]:
                if v not in seen and edge != e and (e in tree or score(edge) >= score(e)):
                    seen.add(v)
                    todo.append(v)
        assert (y in seen) == (e not in tree)
        stats["bridge_or_span"] += 1
    # Original graph path reduction never calls the numbered contraction.
    nodes, paths = core_paths(tree, terminals, score)
    live = {maps[i][x] for x in terminals}
    slots.mirror.contract(vertices, live, chosen, stats)
    assert {decode[x] for x in vertices} == nodes
    actual = {ids[j]: tuple(sorted((decode[x], decode[y]))) for j, (x, y, _, _) in chosen.items()}
    assert Counter((p, score(e)) for e, p in actual.items()) == Counter(
        (p, score(e)) for e, p in paths.items())
    stats["different_names"] += actual.keys() != paths.keys()
    priv = {v: -1-k for k, v in enumerate(sorted(vertices - live))}
    edges = tuple((priv.get(x, x), priv.get(y, y), r, flag) for x, y, r, flag in chosen.values())
    bag = [slots.OFF] * width
    covered = set().union(*matching)
    for x in terminals:
        bag[maps[i][x]] = ranks[x], int(x in covered)
    pins = sorted(slots.mirror.signed.values(bag, edges))
    row = slots.least((tuple(bag), edges))
    assert (row, pins) == slots.numeric(program, maps, width, i, matching, ranks)
    private, ordered = readback(row, pins, {x: decode[x] for x in live}, paths, score)
    assert len(private) == len(nodes - terminals)
    assert set(ordered) == paths.keys()
    for x in terminals:
        assert pins[row[0][maps[i][x]][0]] == ranks[x]
    stats["private_rows"] += bool(private)
    stats["two_private"] += len(private) >= 2
    stats["at_join"] += len(sources) == 2
    stats["edge_maps"] += len(ordered)
    stats["readbacks"] += 1
    return Source(tree, paths, private, ordered)


def check(n, edges, bags, stats):
    program = normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
    width = max(1, max(len(node.bag) for node in program))
    maps = fiber.schedule(program, width)
    pending = {}
    for i, node in enumerate(program):
        sources = [pending.pop(j) for j in node.children]
        piece = set().union(*(es for es, _ in sources))
        if node.edge:
            piece.add(node.edge)
        cells = {}
        for m in slots.core.matchings(piece):
            for ranks in slots.reference.assignments(node.bag, m):
                stats["cells"] += 1
                src = check_cell(program, i, width, maps, sources, piece, m, ranks, stats)
                if src is not None:
                    cells[key(node.bag, m, ranks)] = src
        pending[i] = piece, cells
        stats["nodes"] += 1
    stats["inputs"] += 1


def main():
    stats = Counter()
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)],
                 [(0,), (0, 1, 2), (0, 3, 4)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            check(max(max(b) for b in bags)+1, [e for i, e in enumerate(pairs) if mask >> i & 1],
                  bags, stats)
    check(0, [], [()], stats)
    check(6, [(0, 2), (1, 3), (2, 3), (0, 4), (1, 5), (4, 5)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], stats)
    check(6, [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)], [(0, 1, 2, 3), range(6)], stats)
    assert all(stats[k] for k in ("parallel", "opened", "different_names", "two_private",
                                  "at_join", "scan_rejects"))
    assert stats["cells"] == stats["readbacks"] + stats["scan_rejects"] + stats["rejected_before_scan"]
    print(stats)


if __name__ == "__main__":
    main()
