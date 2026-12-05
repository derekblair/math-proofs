# exp07/rfind.py (native): exhaustive finder for the five GATE0A rules on (GU, m, D); returns the first firing instance or None.
import itertools
def paths(adj, c, x, y, avoid, L, s):
    # all step sequences from x to y with exactly L vertices; yields lists of steps
    out = []
    def rec(cur, seen, n, steps, bounds):
        if n == L:
            if cur == y and all(r >= s + i for i, r in enumerate(sorted(bounds), 1)): out.append(list(steps))
            return
        for v in range(7):
            if v in seen or v in avoid: continue
            if adj(cur, v) and n + 1 <= L:
                steps.append({'type': 'e', 'u': cur, 'v': v}); rec(v, seen | {v}, n + 1, steps, bounds); steps.pop()
            b = c(cur, v)
            if b is not None and n + 2 <= L:
                steps.append({'type': 'c', 'u': cur, 'v': v, 'bound': b, 'src': {'kind': 'SL'}}); rec(v, seen | {v}, n + 2, steps, bounds + [b]); steps.pop()
    rec(x, {x}, 1, [], []); return out
def find(GU, m, D):
    U = 7; E = {frozenset(e) for e in GU}; adj = lambda a, b: frozenset((a, b)) in E
    cap = [D - sum(1 for y in range(U) if y != x and adj(x, y)) for x in range(U)]
    c = lambda a, b: max(0, min(m[a], m[b]) - 2) if (a != b and not adj(a, b)) else None
    for v, u0 in itertools.permutations(range(U), 2):
        for L in itertools.combinations([t for t in range(U) if t not in (v, u0)], 3):
            R = [c(v, t) for t in L]
            if all(adj(u0, t) for t in L) and all(b is not None and b >= 3 for b in R) and sum(R) > cap[v]:
                return {'rule': 'K13P', 'v': v, 'u0': u0, 'leaves_u': list(L)}
    for v in range(U):
        for T in itertools.combinations([t for t in range(U) if t != v], 3):
            R = [c(v, t) for t in T]
            if any(b is None for b in R): continue
            r0, r1, r2 = sorted(R)
            if r0 >= 3 and r1 >= 4 and r0 + r1 + r2 >= cap[v] + 3 and r0 + r2 > cap[v]: return {'rule': 'P3W', 'v': v, 'triple': list(T)}
    for v, x, y in itertools.permutations(range(U), 3):
        if adj(v, x) or adj(v, y): continue
        if min(m[v], m[x], m[y]) >= 3:
            p = paths(adj, c, x, y, {v}, 5, 3)
            if p: return {'rule': 'P5_Pair', 'v': v, 'x': x, 'y': y, 'P5': p[0]}
        if m[v] >= 2 and min(m[x], m[y]) >= 2 and max(m[x], m[y]) >= 3:
            p5 = paths(adj, c, x, y, {v}, 5, 3); p4 = paths(adj, c, x, y, {v}, 4, 3)
            if p5 and p4: return {'rule': 'P5P4_Pair', 'v': v, 'x': x, 'y': y, 'P5': p5[0], 'P4': p4[0]}
    for v1, v2, a1, a2 in itertools.permutations(range(U), 4):
        q = [m[t] for t in (v1, v2, a1, a2)]
        if adj(v1, v2) and adj(a1, a2) and not adj(v1, a1) and not adj(v2, a2) and min(q) >= 3 and max(q) >= 4:
            p = paths(adj, c, a1, a2, {v1, v2}, 4, 2)
            if p: return {'rule': 'P4_Edge', 'v1': v1, 'v2': v2, 'a1': a1, 'a2': a2, 'P4': p[0]}
    return None
