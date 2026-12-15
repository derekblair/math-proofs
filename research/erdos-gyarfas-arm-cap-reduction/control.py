"""Exact, deterministic finite controls for the induced-arm extraction."""
from collections import Counter
from itertools import combinations


class Graph:
    def __init__(self, colors, edges):
        self.colors = dict(colors)
        self.adj = {u: set() for u in colors}
        for u, v in edges:
            assert u != v and self.colors[u] != self.colors[v]
            assert v not in self.adj[u]
            self.adj[u].add(v)
            self.adj[v].add(u)
        assert all(len(a) <= 3 for a in self.adj.values())

    def edges(self):
        return sorted((u, v) for u, a in self.adj.items() for v in a if u < v)

    def induced(self, s):
        s = set(s)
        return Graph({u: self.colors[u] for u in s},
                     [(u, v) for u, v in self.edges() if u in s and v in s])

    def components(self, removed=()):
        rem = set(self.adj)
        bad = set(removed)
        while rem:
            todo = [min(rem)]
            rem.remove(todo[0])
            out = set(todo)
            for u in todo:
                for v in sorted(self.adj[u] & rem):
                    if tuple(sorted((u, v))) not in bad:
                        rem.remove(v)
                        todo.append(v)
                        out.add(v)
            yield out

    def deficits(self):
        d = [[], []]
        for u in sorted(self.adj):
            d[self.colors[u]] += [u] * (3 - len(self.adj[u]))
        assert (len(d[0]) - len(d[1])) == 3 * (
            list(self.colors.values()).count(0) - list(self.colors.values()).count(1)
        )
        return d

    def cut_size(self, s):
        return sum((u in s) != (v in s) for u, v in self.edges())

    def has_c4(self):
        for u, v in combinations(sorted(self.adj), 2):
            if len(self.adj[u] & self.adj[v]) >= 2:
                return True
        return False


def defect_component(g):
    comps = [s for s in g.components() if any(len(g.adj[u]) < 3 for u in s)]
    assert len(comps) == 1, comps
    return g.induced(comps[0])


def extract(g, log):
    """Connected nonsingleton shore with legal two or three cut deficits."""
    g = defect_component(g)
    while True:
        d = g.deficits()
        sizes = tuple(map(len, d))
        if sizes == (1, 1):
            u, v = d[0][0], d[1][0]
            if v in g.adj[u]:
                rem = {u, v}
                log['adjacent_two_pole_peels'] += 1
            else:
                rem = {u}
                log['nonadjacent_two_pole_exits'] += 1
            g = defect_component(g.induced(set(g.adj) - rem))
            continue
        if sizes not in ((3, 0), (0, 3)) or len(g.adj) <= 1:
            raise ValueError('not a nontrivial allowable shore')
        ports = d[0] or d[1]
        if len(set(ports)) == 3:
            assert all(len(g.adj[u]) == 2 for u in ports)
            return g
        leaves = [u for u in set(ports) if len(g.adj[u]) == 1]
        assert len(leaves) == 1
        log['repeated_deficit_leaf_peels'] += 1
        g = defect_component(g.induced(set(g.adj) - set(leaves)))


def extract_cut(cap, hub, shore, log):
    s = set(shore)
    assert not any(cap.deficits())
    if (hub in s or len(s) <= 1 or len(cap.adj) - len(s) <= 1
            or cap.cut_size(s) not in (2, 3)):
        raise ValueError('not a permitted cut')
    h = extract(cap.induced(s), log)
    assert set(h.adj) <= s < set(cap.adj) - {hub}
    assert cap.induced(h.adj).edges() == h.edges()
    return h


def all_small_cuts(cap):
    for k in (1, 2, 3):
        for F in combinations(cap.edges(), k):
            for s in cap.components(F):
                if 1 < len(s) < len(cap.adj) - 1 and cap.cut_size(s) <= k:
                    yield s


def k33():
    return Graph({u: int(u >= 3) for u in range(6)},
                 [(u, v) for u in range(3) for v in range(3, 6)])


def heawood():
    return Graph({i: int(i >= 7) for i in range(14)},
                 [(i, 7 + (i + d) % 7) for i in range(7) for d in (0, 1, 3)])


def delete_edges(g, removed):
    return Graph(g.colors, sorted(set(g.edges()) - set(removed)))


def fresh_pair(g, a, b):
    assert g.colors[a] == 0 and g.colors[b] == 1
    u, v = max(g.adj) + 1, max(g.adj) + 2
    return Graph(g.colors | {u: 1, v: 0}, g.edges() + [(a, u), (u, v), (b, v)]), v, u


def glue(g, links):
    offset = max(g.adj) + 1
    c = g.colors | {u + offset: 1 - col for u, col in g.colors.items()}
    e = g.edges() + [(u + offset, v + offset) for u, v in g.edges()]
    e += [(u, v + offset) for u, v in links]
    cap = Graph(c, e)
    assert not any(cap.deficits())
    assert len(list(cap.components())) == 1
    return cap, offset


def check_four_shore(g):
    while True:
        d = g.deficits()
        assert tuple(map(len, d)) == (2, 2)
        P = set(d[0] + d[1])
        assert len(P) == 4
        adj = [(u, v) for u, v in g.edges() if u in P and v in P]
        assert len({u for pair in adj for u in pair}) == 2 * len(adj)
        if not adj:
            return g
        u, v = adj[0]
        g = g.induced(set(g.adj) - {u, v})
        assert len(list(g.components())) == 1


log = Counter()
base = k33()
pole = delete_edges(base, [(0, 3)])
cap, hub = glue(pole, [(0, 0), (3, 3)])
assert len(extract_cut(cap, hub, pole.adj, log).adj) == 5

p1, a, b = fresh_pair(pole, 0, 3)
p2, a, b = fresh_pair(p1, a, b)
cap, hub = glue(p2, [(a, a), (b, b)])
assert len(extract_cut(cap, hub, p2.adj, log).adj) == 5
assert log['adjacent_two_pole_peels'] == 2

arm = base.induced(set(base.adj) - {0})
ports = arm.deficits()[1]
cap, offset = glue(arm, [(u, u) for u in ports])
assert len(extract_cut(cap, offset + 1, arm.adj, log).adj) == 5

leaf = Graph(pole.colors | {6: 1}, pole.edges() + [(0, 6)])
cap, hub = glue(leaf, [(6, 6), (6, 3), (3, 6)])
assert len(extract_cut(cap, hub, leaf.adj, log).adj) == 5
assert log['repeated_deficit_leaf_peels'] == 1

for cap in (base, heawood()):
    assert not list(all_small_cuts(cap))
    for bad_shore in ({1}, set(cap.adj) - {0}, {0, 1}):
        try:
            extract_cut(cap, 0, bad_shore, log)
        except ValueError:
            log['negative_cut_rejections'] += 1
        else:
            raise AssertionError('invalid shore accepted')

base = heawood()
F, = [((0, 7), (2, 9))]
assert set(F) <= set(base.edges())
g = delete_edges(base, F)
assert check_four_shore(g).edges() == g.edges()
extended, _, _ = fresh_pair(g, 0, 7)
cap, _ = glue(extended, [(u, v) for side in extended.deficits() for u, v in zip(side, reversed(side))])
assert cap.cut_size(extended.adj) == 4 and not cap.has_c4()
assert check_four_shore(extended).edges() == g.edges()
log['four_shore_independent_ports'] += 1
log['four_shore_matched_pair_peels'] += 1

assert log == Counter(adjacent_two_pole_peels=2, nonadjacent_two_pole_exits=3,
                      repeated_deficit_leaf_peels=1, negative_cut_rejections=6,
                      four_shore_independent_ports=1, four_shore_matched_pair_peels=1)
for k, v in sorted(log.items()):
    print(k, v)
print('all deterministic extraction controls passed')

# Explicit honeycomb C16 boundary and radius-three count.
from collections import deque
F = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, -1), (0, 1, -1), (1, 0, -1)]


def hex_neighbors(v):
    t, i, j = v
    s = 2*t - 1
    return [(1-t, i, j), (1-t, i+s, j), (1-t, i, j+s)]


edge_counts = Counter()
for i, j in ((0, 0), (-1, 0), (-1, 1), (-2, 0)):
    W = [(c, x+i, y+j) for c, x, y in F]
    for u, v in zip(W, W[1:] + W[:1]):
        assert v in hex_neighbors(u) and u in hex_neighbors(v)
        edge_counts[tuple(sorted((u, v)))] += 1
assert Counter(edge_counts.values()) == Counter({1: 16, 2: 4})
boundary = [z for z, n in edge_counts.items() if n == 1]
vertices = {v for z in boundary for v in z}
boundary_graph = Graph({i: v[0] for i, v in enumerate(sorted(vertices))},
                       [(sorted(vertices).index(u), sorted(vertices).index(v)) for u, v in boundary])
assert len(vertices) == 16 and all(len(L) == 2 for L in boundary_graph.adj.values())
assert len(list(boundary_graph.components())) == 1

queue = deque([((0, 0, 0), 0)])
dist = {(0, 0, 0): 0}
while queue:
    v, d = queue.popleft()
    if d == 3:
        continue
    for w in hex_neighbors(v):
        if w not in dist:
            dist[w] = d + 1
            queue.append((w, d+1))
assert Counter(dist.values()) == Counter({0: 1, 1: 3, 2: 6, 3: 9})
print('honeycomb shared edges 4, boundary cycle 16, radius-three ball 19')
