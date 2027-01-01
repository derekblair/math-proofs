"""Check vertex restoration, the two exceptional links and the line graph of K5."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from clique_reduction import FOURS, PAIRS, Q, V, complete, live_degree, maximal_cliques, pairs


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def contains_obstruction(adj, c):
    for x, y in pairs(c):
        if y in adj[x]:
            common = adj[x] & adj[y]
            if not common or c & common:
                return True
    return False


def independent(adj, vertices):
    return all(y not in adj[x] for x, y in pairs(vertices))


def reduce_graph(adj, counts):
    """Isolate a vertex at the first undetermined four-clique.
    Once all are determined, use the earlier edge deletion procedure.
    """
    original = maximal_cliques(adj)
    choices = {}
    for q in FOURS:
        if not complete(adj, q):
            continue
        edge = next(((x, y) for x, y in pairs(q)
                     if all(q <= c for c in original if {x, y} <= c)), None)
        if edge:
            choices[q] = edge
            continue
        counts['undetermined'] += 1
        good = []
        for x in sorted(q):
            found = False
            for y in sorted(q-{x}):
                missed = adj[x]-adj[y]
                if independent(adj, missed):
                    assert all(c & missed for c in original if x in c)
                    good.append((x, missed))
                    found = True
            if live_degree(adj, x) <= 5 or sum(x in f and complete(adj, f) for f in FOURS)==1:
                assert found
        assert good
        x, missed = good[0]
        off = graph(7, ((u, v) for u, v in PAIRS if x not in (u, v) and v in adj[u]))
        result = reduce_graph(off, counts)
        result[x] = missed
        for v in missed:
            result[v].add(x)
            assert not result[x] & result[v]
        break
    else:
        result = [row.copy() for row in adj]
        for q, (x, y) in choices.items():
            if complete(result, q):
                result[x].remove(y)
                result[y].remove(x)
    assert all(a <= b for a, b in zip(result, adj))
    assert all(not complete(result, q) for q in FOURS)
    assert all(contains_obstruction(result, c) for c in original)
    return result


def hosts():
    rest = [(x, y) for x, y in PAIRS if not {x, y} <= Q]
    counts = Counter()
    for mask in range(1 << len(rest)):
        adj = graph(len(V), list(pairs(Q)) + [e for i, e in enumerate(rest) if mask >> i & 1])
        before = counts['undetermined']
        reduce_graph(adj, counts)
        counts['hosts'] += 1
        counts['new'] += counts['undetermined'] > before
    print('seven-vertex hosts, new hosts, restorations', counts['hosts'], counts['new'],
          counts['undetermined'], flush=True)
    assert counts['hosts'] == 32768 and counts['new'] == 32768-31316


def subsets(vertices):
    for n in range(len(vertices)+1):
        for s in combinations(vertices, n):
            yield frozenset(s)


def cliques(adj):
    vertices = set(range(len(adj)))
    return [s for s in subsets(vertices) if s and complete(adj, s)
            and not any(s <= adj[x] for x in vertices-s)]


def forms(edges):
    return {frozenset(tuple(sorted((p[x], p[y]))) for x, y in edges)
            for p in permutations(range(6))}


def links():
    # Pad with isolates to size six, fixing a triangle on vertices 0,1,2.
    prism = forms([(0,1), (1,2), (0,2), (3,4), (4,5), (3,5), (0,3), (1,4), (2,5)])
    twins = forms([(i, (i+1)%5) for i in range(5)]+[(0,5), (1,5), (4,5)])
    fixed = frozenset(pairs(range(3)))
    rest = sorted(set(pairs(range(6)))-fixed)
    counts = Counter()
    for extra in subsets(rest):
        edges = fixed | extra
        adj = graph(6, edges)
        maximal = cliques(adj)
        found = any(independent(adj, s) and all(c & s for c in maximal)
                    for s in subsets(range(6)))
        assert found == (edges not in prism and edges not in twins)
        counts['strong' if found else 'prism' if edges in prism else 'twins'] += 1
        for y in range(3):
            if independent(adj, set(range(6))-adj[y]):
                assert found
        if sum(complete(adj, t) for t in combinations(range(6), 3)) == 1:
            assert found
    print('links with strong independent set, prism, doubled cycle',
          counts['strong'], counts['prism'], counts['twins'])
    assert counts == {'strong':4072, 'prism':6, 'twins':18}


def line_graph():
    edges = list(pairs(range(5)))
    adj = graph(10, ((i, j) for i, j in pairs(range(10)) if set(edges[i]) & set(edges[j])))
    colors = [sum(e)%5 for e in edges]
    red = graph(10, ((i, j) for i, j in pairs(range(10)) if j in adj[i]
                     and (colors[i]-colors[j])%5 in (1,4)))
    maximal = cliques(adj)
    assert Counter(map(len, maximal)) == {3:10, 4:5}
    assert all(contains_obstruction(red, c) for c in maximal)
    assert all(not complete(red, t) for t in combinations(range(10), 3))
    print('line graph, maximal cliques hit by lone edges', len(maximal))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    hosts()
    links()
    line_graph()
