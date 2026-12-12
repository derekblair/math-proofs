from itertools import combinations

def convolve(x, y):
    return {u + v for u in x for v in y}

def lengths_from_cactus(polygons, local):
    """All cycle lengths for the split-port cactus model described in PROOF.md."""
    a = len(local)
    assert a > 0
    adj = [[] for _ in range(a + len(polygons))]
    for i, (sites, edge_lengths) in enumerate(polygons, a):
        assert len(sites) == len(set(sites)) == len(edge_lengths) >= 2
        assert all(0 <= v < a for v in sites)
        for v in sites:
            adj[v].append(i)
            adj[i].append(v)
    order, parent = [0], {0: -1}
    for v in order:
        for w in adj[v]:
            if w == parent[v]:
                continue
            assert w not in parent
            parent[w] = v
            order.append(w)
    assert len(order) == len(adj)
    dp = [set() for _ in adj]
    out = set()
    for v in reversed(order):
        kids = [w for w in adj[v] if w != parent[v]]
        if v >= a:
            subtotal = {sum(polygons[v - a][1])}
            for w in kids:
                subtotal = convolve(subtotal, dp[w])
            dp[v] = subtotal
            continue
        assert len(local[v]) + len(adj[v]) == 3
        out.update(x + y for x, y in combinations(local[v], 2))
        choices = set(local[v])
        for i, w in enumerate(kids):
            choices.update(dp[w])
            out.update(x + y for x in local[v] for y in dp[w])
            for z in kids[i+1:]:
                out.update(convolve(dp[w], dp[z]))
        dp[v] = choices
    return out
