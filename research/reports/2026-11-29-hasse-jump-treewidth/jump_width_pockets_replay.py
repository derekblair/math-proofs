"""Build a guide with bounded internal bags and large private leaves.

The search receives only a graph and t,p. A short torso and small components
outside it suffice for success. A successful search by itself need not imply
that promise. The exhaustive modulator test is used only for comparison.
"""

from collections import Counter, deque
from itertools import combinations, product
from random import Random

from jump_width_completion_replay import accepts


def components(graph, live):
    unseen = set(live)
    while unseen:
        seed = unseen.pop()
        part, stack = {seed}, [seed]
        while stack:
            new = graph[stack.pop()] & unseen
            part.update(new)
            stack.extend(new)
            unseen.difference_update(new)
        yield part


def cut(graph, live, left, right, limit):
    """Smallest vertex cut avoiding left and right, or None above limit."""
    high = limit+1
    residual = {}

    def arc(u, v, value):
        residual.setdefault(u, {})[v] = value
        residual.setdefault(v, {})[u] = 0

    for x in live:
        arc(2*x, 2*x+1, high if x in left or x in right else 1)
        for y in graph[x] & live:
            arc(2*x+1, 2*y, high)
    # Start on outgoing ports, end on incoming ports.
    sources = {2*x+1 for x in left}
    targets = {2*x for x in right}
    for _ in range(high):
        reached = dict.fromkeys(sources)
        queue = deque(sorted(sources))
        while queue:
            u = queue.popleft()
            if u in targets:
                while u not in sources:
                    v = reached[u]
                    residual[v][u] -= 1
                    residual[u][v] += 1
                    u = v
                break
            for v, capacity in residual[u].items():
                if capacity and v not in reached:
                    reached[v] = u
                    queue.append(v)
        else:
            answer = {x for x in live if 2*x in reached and 2*x+1 not in reached}
            assert len(answer) <= limit and not answer & (left | right)
            return answer
    return None


def balanced(graph, live, marks, t):
    names = sorted(marks)
    for colours in product(range(3), repeat=len(names)):
        if colours.count(2) > t or max(colours.count(0), colours.count(1)) > 3*t:
            continue
        left, right, sep = ({x for x, c in zip(names, colours) if c == i}
                            for i in range(3))
        if min(left) > min(right) or any(graph[x] & right for x in left):
            continue
        extra = cut(graph, live-sep, left, right, t-len(sep))
        if extra is not None:
            return sep | extra
    return None


def shrink(graph, live, anchors, t, p, stats):
    """Hit a connected (p+1)-set at an anchor of any oversized part."""
    if not t:
        return (set() if all(len(d) <= p or not d & anchors
                            for d in components(graph, live)) else None)
    for seed in sorted(anchors):
        part, stack = {seed}, [seed]
        while stack and len(part) <= p:
            x = stack.pop()
            for y in sorted((graph[x] & live) - part):
                part.add(y)
                stack.append(y)
                if len(part) > p:
                    break
        if len(part) > p:
            assert len(part) == p+1 and seed in part
            for v in sorted(part - anchors):
                stats['deletion trials'] += 1
                sub = shrink(graph, live-{v}, anchors, t-1, p, stats)
                if sub is not None:
                    return sub | {v}
            return None
    return set()


def pockets(graph, t, p, stats):
    """Return (bag, children), or certify failure of the promise."""
    def visit(live, boundary):
        assert boundary <= live and len(boundary) <= 4*t
        if len(live) <= 4*t+1:
            return live, []
        marks = boundary | set(sorted(live-boundary)[:4*t+1-len(boundary)])
        assert len(marks) == 4*t+1
        sep = balanced(graph, live, marks, t)
        anchors = set()
        if sep is None:
            for names in combinations(sorted(marks), 2*t+1):
                stats['anchor guesses'] += 1
                anchors = set(names)
                sep = shrink(graph, live, anchors, t, p, stats)
                if sep is not None:
                    break
            else:
                stats['failed splits'] += 1
                return None
            stats['heavy splits'] += 1
        else:
            stats['balanced splits'] += 1
        assert len(sep) <= t and not sep & anchors
        bag, children = marks | sep, []
        remaining = 0
        for part in components(graph, live-sep):
            child = part | sep
            if part & anchors:
                assert len(part) <= p
                children.append((child, []))
            else:
                assert len(part & marks) <= 3*t and child < live
                remaining += len(child - bag)
                subtree = visit(child, child & bag)
                if subtree is None:
                    return None
                children.append(subtree)
        assert remaining < len(live-boundary)
        return bag, children

    return visit(set(graph), set())


def verify(graph, t, p, tree, stats):
    """Check vertex subtrees, all edges and the torso induced by internal bags."""
    nodes, seen, core = [], set(), set()
    pending = [(set(), tree)]
    while pending:
        parent, (bag, children) = pending.pop()
        assert not (seen & bag) - parent
        seen.update(bag)
        nodes.append(bag)
        # A root or small terminal bag can itself serve as a torso bag.
        if children or len(bag) <= 5*t+1:
            assert len(bag) <= 5*t+1
            core.update(bag)
        else:
            assert len(bag-parent) <= p
            stats['large leaves'] += 1
        pending.extend((bag, child) for child in children)
    assert seen == set(graph) and len(nodes) <= 1+len(graph)**2
    assert all(any({v, w} <= bag for bag in nodes) for v in graph for w in graph[v])
    for part in components(graph, seen-core):
        contacts = set().union(*(graph[v] for v in part)) - part
        assert len(part) <= p and any(contacts <= b and b <= core for b in nodes)
    stats['nodes'] += len(nodes)


def oracle(graph, t, p):
    """Try every torso, filling the neighbourhood of each removed component."""
    for size in range(len(graph)+1):
        for names in combinations(graph, size):
            core = frozenset(names)
            outside = list(components(graph, set(graph) - core))
            if any(len(d) > p for d in outside):
                continue
            pairs = {(u, v) for u, v in combinations(names, 2) if v in graph[u]}
            for d in outside:
                contact = set().union(*(graph[x] for x in d)) & core
                pairs.update(combinations(sorted(contact), 2))
            if accepts(core, frozenset(pairs), t-1):
                return True
    return False


def trial(n, edges, t, p, stats, promised=None):
    graph = {v: set() for v in range(n)}
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    tree = pockets(graph, t, p, stats)
    if promised is None:
        promised = oracle(graph, t, p)
    stats['instances'] += 1
    stats['promised'] += promised
    if tree is None:
        assert not promised
        stats['rejected'] += 1
    else:
        verify(graph, t, p, tree, stats)
        stats['accepted outside promise'] += not promised
    return tree


def main():
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
            for t in range(3):
                for p in (0, 2, 4):
                    trial(n, edges, t, p, stats)
            # At t=1 use five marks with a sixth unmarked vertex. Try
            # both a missed component and a neighbour of every mark.
            if n == 5:
                for extra in ([], [(v, n) for v in range(n)]):
                    for p in (2, 4, 5):
                        trial(n+1, edges+extra, 1, p, stats)
    assert stats['heavy splits'] and stats['balanced splits'] and stats['rejected']
    print('labelled through five and two extensions of every five', dict(sorted(stats.items())))

    stats = Counter()
    rng = Random(19693)
    for n, t in ((7, 1), (10, 2)):
        for _ in range(40):
            threshold = rng.random()
            edges = [e for e in combinations(range(n), 2) if rng.random() < threshold]
            for p in (2, n-2, n-1):
                trial(n, edges, t, p, stats)
    assert stats['deletion trials'] and stats['heavy splits'] and stats['balanced splits']
    print('larger exhaustive oracle comparisons', dict(sorted(stats.items())))

    stats = Counter()
    for t in (1, 2):
        # One cut vertex with several cliques joined at it. Their interiors
        # form pockets larger than the entire internal bag allowance.
        p = 5*t+4
        n = 5*p+1
        edges = []
        for i in range(5):
            edges.extend(combinations([n-1, *range(i*p, (i+1)*p)], 2))
        assert trial(n, edges, t, p, stats, promised=True)
        # A path is a torso of bag size two with no private vertices.
        assert trial(n, [(v, v+1) for v in range(n-1)], 2, 0, stats, promised=True)
    assert stats['large leaves'] and stats['deletion trials']
    print('promised paths and cliques sharing a vertex', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
