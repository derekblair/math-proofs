# exp07/rcheck.py (native re-check of Neon's GATE0A certificates; written independently of /tmp/k4d9_0a/gate0a.py).
# Re-derives cap from GU_edges and D, takes m from the orbit file (never from the certificate), and checks the hypotheses of
# the five rules K13P, P3W, P5_Pair, P5P4_Pair and P4_Edge exactly as stated in GATE0A.md section (1).
import json, sys
def check(GU, m, D, ct):
    U = 7; E = {frozenset(e) for e in GU}; adj = lambda a, b: frozenset((a, b)) in E
    cap = [D - sum(1 for y in range(U) if y != x and adj(x, y)) for x in range(U)]
    if any(m[x] > cap[x] or m[x] < 0 for x in range(U)): return 'm>cap'
    c = lambda a, b: max(0, min(m[a], m[b]) - 2) if (a != b and not adj(a, b)) else None   # SL bound, non-adjacent pairs only
    def path(steps, x, y, avoid, L, s):
        cur = x; seen = {x}; n = 1; bounds = []
        for st in steps:
            u, v = st['u'], st['v']
            if u != cur or v in seen or v in avoid: return False
            if st['type'] == 'e':
                if not adj(u, v): return False
                n += 1
            elif st['type'] == 'c':
                b = c(u, v)
                if b is None or st.get('src', {}).get('kind') != 'SL': return False
                bounds.append(b); n += 2
            else: return False
            seen.add(v); cur = v
        if cur != y or n != L: return False
        return all(r >= s + i for i, r in enumerate(sorted(bounds), 1))
    r = ct['rule']
    if r == 'P5_Pair':
        v, x, y = ct['v'], ct['x'], ct['y']
        ok = len({v, x, y}) == 3 and not adj(v, x) and not adj(v, y) and min(m[v], m[x], m[y]) >= 3 and path(ct['P5'], x, y, {v}, 5, 3)
    elif r == 'P5P4_Pair':
        v, x, y = ct['v'], ct['x'], ct['y']
        ok = (len({v, x, y}) == 3 and not adj(v, x) and not adj(v, y) and m[v] >= 2 and min(m[x], m[y]) >= 2 and max(m[x], m[y]) >= 3
              and path(ct['P5'], x, y, {v}, 5, 3) and (path(ct['P4'], x, y, {v}, 4, 3) or path(ct['P4'], y, x, {v}, 4, 3)))
    elif r == 'P4_Edge':
        v1, v2, a1, a2 = ct['v1'], ct['v2'], ct['a1'], ct['a2']; q = [m[t] for t in (v1, v2, a1, a2)]
        ok = (len({v1, v2, a1, a2}) == 4 and adj(v1, v2) and adj(a1, a2) and not adj(v1, a1) and not adj(v2, a2)
              and min(q) >= 3 and max(q) >= 4 and path(ct['P4'], a1, a2, {v1, v2}, 4, 2))
    elif r == 'K13P':
        v, u0 = ct['v'], ct['u0']; L = ct['leaves_u']
        if len({v, u0, *L}) != 5: return 'distinct'
        R = [c(v, t) for t in L]
        ok = all(adj(u0, t) for t in L) and all(b is not None and b >= 3 for b in R) and sum(R) > cap[v]
    elif r == 'P3W':
        v = ct['v']; T = ct['triple']
        if len({v, *T}) != 4: return 'distinct'
        R = [c(v, t) for t in T]
        if any(b is None for b in R): return 'adj'
        r0, r1, r2 = sorted(R)
        ok = r0 >= 3 and r1 >= 4 and r0 + r1 + r2 >= cap[v] + 3 and r0 + r2 > cap[v]
    else: return 'unknown rule'
    return 'OK' if ok else 'FAIL'
if __name__ == '__main__':
    orb = json.load(open(sys.argv[1])); res = json.load(open(sys.argv[2])); D = int(sys.argv[3]); key = sys.argv[4]
    certs = res['delta9']['orbits'] if key == 'delta9' else res['delta10_calibration']['vectors']
    out = {}
    for i, o in enumerate(orb):
        e = certs[i]
        assert key != 'delta9' or (e['idx'] == i and e['F_id'] == o['F_id'] and e['m'] == o['m'])
        v = check(o['GU_edges'], o['m'], D, e['cert']); out[v] = out.get(v, 0) + 1
        if v != 'OK': print('NOT OK', i, v, o, e['cert'])
    print('RCHECK', key, D, out)
