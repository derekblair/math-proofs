"""Check the fixed-slot recurrence against histories and numeric piece cells.

All coefficient comparisons keep attainable keys with zero mass. Shared
routines are named explicitly. No Lean code is executed.
"""
from collections import Counter
from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple

from urm_nice import normalize


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


mirror = load("urm-transition-audit")
reference = load("urm-nice-audit")
core = reference.core
least = lru_cache(maxsize=8192)(mirror.least)
OFF = (-1, 0)


def slots(program):
    """Color from the empty root down. Both children inherit join labels."""
    width = max(len(node.bag) for node in program)
    maps = [None] * len(program)
    maps[-1] = {}
    for i in reversed(range(len(program))):
        for j in program[i].children:
            child = {v: maps[i][v] for v in program[j].bag if v in maps[i]}
            free = iter(sorted(set(range(width)) - set(child.values()), reverse=True))
            for v in program[j].bag:
                if v not in child:
                    child[v] = next(free)
            maps[j] = child
    return width, maps


def ghosts(edges):
    return {x for e in edges for x in e[:2] if x < 0}


class Projection(NamedTuple):
    """Keep the old scale until all consumers have read the surviving ranks."""
    row: tuple
    exposed: set
    retained: set

    def signed(self):
        return self.row, (-1)**len(self.exposed - self.retained)


def unchanged(row):
    pins = mirror.signed.values(*row)
    return Projection(row, pins, pins)


def finish(bag, edges, exposed, stats, *, present=least):
    """Mirror the numbered scan and deletion order, including isolated slots."""
    width = len(bag)
    private = ghosts(edges)
    assert private == set(range(-len(private), 0))
    vertices = set(range(width + len(private)))
    terminals = {i for i, (r, _) in enumerate(bag) if r >= 0}

    def number(i):
        return width - 1 - i if i < 0 else i

    numbered = {i: (number(x), number(y), r, f) for i, (x, y, r, f) in enumerate(edges)}
    tree = mirror.scan(sorted(vertices), numbered)
    if tree is None:
        stats["losses"] += 1
        return
    mirror.contract(vertices, terminals, tree, stats)
    assert vertices & set(range(width)) == terminals
    assert len(tree) <= len(vertices) <= 3 * len(terminals)
    named = {x: -1 - j for j, x in enumerate(sorted(vertices - terminals))}
    edges = tuple((named.get(x, x), named.get(y, y), r, f) for x, y, r, f in tree.values())
    pins = mirror.signed.values(bag, edges)
    assert pins <= exposed
    yield Projection(present((tuple(bag), edges)), exposed, pins)


def vertex_details(row, x, add, stats, *, present=least):
    bag, edges = row
    if add:
        assert bag[x] == OFF and all(x not in e[:2] for e in edges)
        yield unchanged(row)
        # Put the new singleton into every gap and every equality class.
        for new in range(2 * core.ranks(*row) + 1):
            newbag = [(2*r+1, d) for r, d in bag]
            newbag[x] = (new, 0)
            newedges = tuple((u, v, 2*r+1, f) for u, v, r, f in edges)
            pins = mirror.signed.values(newbag, newedges)
            yield Projection(present((tuple(newbag), newedges)), pins, pins)
    else:
        if bag[x][0] >= 0 and not bag[x][1]:
            stats["uncovered"] += 1
            return
        newbag = list(bag)
        newbag[x] = OFF
        extra = -1 - len(ghosts(edges))
        moved = tuple((extra if u == x else u, extra if v == x else v, r, f)
                      for u, v, r, f in edges)
        if sum(extra in e[:2] for e in moved) >= 3:
            stats["branch_forgets"] += 1
        yield from finish(newbag, moved, mirror.signed.values(*row), stats, present=present)


def vertex(row, x, add, stats):
    for outcome in vertex_details(row, x, add, stats):
        yield outcome.signed()


def edge_details(row, x, y, take, stats, *, present=least):
    bag, edges = row
    a, d = bag[x]
    b, e = bag[y]
    if min(a, b) < 0:
        if not take:
            yield unchanged(row)
        return
    if take and (a != b or d or e):
        return
    newbag = list(bag)
    if take:
        newbag[x] = newbag[y] = (a, 1)
    extended = (*edges, (x, y, min(a, b), 1 - take))
    yield from finish(newbag, extended, mirror.signed.values(*row), stats, present=present)


def edge(row, x, y, take, stats):
    for outcome in edge_details(row, x, y, take, stats):
        yield outcome.signed()


def combine_details(left, right, stats, *, present=least):
    for code in mirror.join_codes(left, right):
        it = iter(code)
        bag = [(next(it), d + e) if r >= 0 else OFF
               for (r, d), (_, e) in zip(left[0], right[0])]
        edges = []
        shift = 0
        for _, child in (left, right):
            edges.extend((u - shift if u < 0 else u, v - shift if v < 0 else v, next(it), f)
                         for u, v, r, f in child)
            shift += len(ghosts(child))
        assert next(it, None) is None
        for outcome in finish(bag, edges, set(code), stats, present=present):
            yield code, outcome


def combine_codes(left, right, stats):
    for code, outcome in combine_details(left, right, stats):
        yield code, *outcome.signed()


def combine(left, right, stats):
    for _, row, sign in combine_codes(left, right, stats):
        yield row, sign


def choices(i, program, maps, states, weights, req, ban, stats):
    node = program[i]
    if node.edge:
        x, y = map(maps[i].__getitem__, node.edge)
        for take in (0, 1):
            if node.edge in (ban if take else req):
                continue
            for out, sign in edge(states[0], x, y, take, stats):
                yield out, take * weights[node.edge], take, sign * (-1)**take
    else:
        if len(states) == 2:
            branches = combine(*states, stats)
        else:
            j, = node.children
            v, = maps[i].keys() ^ maps[j].keys()
            add = v in maps[i]
            x = (maps[i] if add else maps[j])[v]
            branches = vertex(states[0], x, add, stats)
        for out, sign in branches:
            yield out, 0, 0, sign


def plus(tab, key, score, degree, coeff):
    if key not in tab or score > tab[key][0]:
        tab[key] = score, Counter()
    if score == tab[key][0]:
        tab[key][1][degree] += coeff


def evaluate(program, maps, width, weights, req, ban, stats):
    """Compare eager key aggregation to all histories, keeping multiplicities."""
    saved = {}
    for i, node in enumerate(program):
        if not node.children:
            start = ((OFF,) * width, ())
            table = {start: (0, Counter({0: 1}))}
            histories = {start: Counter({(0, 0, 1): 1})}
        else:
            children = [saved.pop(j) for j in node.children]
            table, histories = {}, {}
            for keys in product(*(c[0] for c in children)):
                optimal = [c[0][key] for c, key in zip(children, keys)]
                all_terms = [c[1][key] for c, key in zip(children, keys)]
                for out, delta, deg, factor in choices(i, program, maps, keys, weights, req, ban, stats):
                    score = delta + sum(w for w, _ in optimal)
                    for combo in product(*(poly.items() for _, poly in optimal)):
                        coeff = factor
                        for _, a in combo:
                            coeff *= a
                        plus(table, out, score, deg + sum(d for d, _ in combo), coeff)
                    full = histories.setdefault(out, Counter())
                    for terms in product(*(terms.items() for terms in all_terms)):
                        w, d, sign, count = delta, deg, factor, 1
                        for (a, k, s), mult in terms:
                            w, d, sign, count = w+a, d+k, sign*s, count*mult
                        full[w, d, sign] += count
        brute = {}
        for key, terms in histories.items():
            for (w, d, sign), count in terms.items():
                plus(brute, key, w, d, sign*count)
                stats["histories"] += count
        assert table == brute
        for (bag, edges), (_, poly) in table.items():
            assert all(bag[j] == OFF for j in set(range(width)) - set(maps[i].values()))
            assert all(r >= 0 or not d for r, d in bag)
            assert all(x < 0 or bag[x][0] >= 0 for e in edges for x in e[:2])
            stats["cancelled"] += not any(poly.values())
        saved[i] = table, histories
        yield table


def numeric(program, maps, width, i, matching, ranks):
    """Follow the same tie rule with numeric pins, union-find and path suppression."""
    node = program[i]
    forest = []
    for j in node.children:
        child = numeric(program, maps, width, j, matching, ranks)
        if child is None:
            return None
        (_, edges), pins = child
        # Rename all private endpoints, including any newly forgotten vertex.
        hidden = {x for e in edges for x in e[:2] if x not in maps[i].values()}
        offset = len(ghosts(forest))
        fresh = {x: -1-offset-k for k, x in enumerate(sorted(hidden))}
        forest.extend((fresh.get(x, x), fresh.get(y, y), pins[r], f) for x, y, r, f in edges)
    if node.edge and all(x in ranks for x in node.edge):
        x, y = node.edge
        forest.append((maps[i][x], maps[i][y], min(ranks[x], ranks[y]), int(node.edge not in matching)))
    forest = core.kruskal(forest)
    if forest is None:
        return None
    bag = [OFF] * width
    for v, x in maps[i].items():
        bag[x] = (ranks.get(v, -1), int(any(v in e for e in matching)))
    row, values = core.compress(range(width), bag, forest, report_retained=True)
    return least(row), sorted(values)


def check(n, edges, bags, parents, stats):
    program = normalize(n, edges, bags, parents)
    width, maps = slots(program)
    zero = {e: 0 for e in edges}
    costs = {e: (-7, 0, 2**100, 3)[i % 4] for i, e in enumerate(edges)}
    tests = [(zero, set(), set()), (costs, set(), set())]
    if edges:
        tests.extend([(costs, set(edges[:1]), set(edges[1:2])),
                      (zero, set(edges[:1]), set(edges[:1]))])
    for weights, req, ban in tests:
        pieces = []
        for i, actual in enumerate(evaluate(program, maps, width, weights, req, ban, stats)):
            node = program[i]
            piece = set().union(*(pieces[j] for j in node.children))
            if node.edge:
                piece.add(node.edge)
            pieces.append(piece)
            expected = {}
            for matching in core.matchings(piece):
                if (req & piece) - matching or ban & matching:
                    continue
                score = sum(weights[e] for e in matching)
                for ranks in reference.assignments(node.bag, matching):
                    stats["cells"] += 1
                    run = numeric(program, maps, width, i, matching, ranks)
                    assert (run is not None) == reference.safe(piece, matching, ranks)
                    if run is not None:
                        key, pins = run
                        sign = (-1)**(len(matching) + len(set(ranks.values()) - set(pins)))
                        plus(expected, key, score, len(matching), sign)
            assert actual == expected, (i, edges, req, ban, actual.keys() ^ expected.keys())
            stats["tables"] += 1
            stats["joins"] += len(node.children) == 2
            stats["entries"] += len(actual)
        literal = {}
        for matching in core.matchings(edges):
            if req <= matching and not ban & matching and core.unique_matching(edges, matching):
                plus(literal, ((OFF,) * width, ()), sum(weights[e] for e in matching), len(matching), 1)
        assert actual == literal
        stats["roots"] += 1


def main():
    stats = Counter()
    check(0, [], [()], [None], stats)
    for bags in [[range(4)], [(0, 1), (0, 1, 2), (0, 1, 3)]]:
        pairs = sorted(set().union(*(set(combinations(bag, 2)) for bag in bags)))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            check(4, edges, bags, [None] + [0] * (len(bags) - 1), stats)
    # Slot 3 is reused for a new leaf above a forgotten degree-three center.
    check(5, [(0, 3), (1, 3), (2, 3), (0, 4)],
          [(0, 1, 2, 4), (0, 1, 2, 3)], [None, 0], stats)
    check(5, [(i, j) for i in range(3) for j in (3, 4)],
          [(0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 4)], [None, 0, 0], stats)
    check(6, [(0, 2), (2, 3), (1, 3), (0, 4), (4, 5), (1, 5)],
          [(0, 1), (0, 1, 2, 3), (0, 1, 4, 5)], [None, 0, 0], stats)
    assert stats["branch_forgets"] and stats["losses"] and stats["cancelled"]
    print(stats)


if __name__ == "__main__":
    main()
