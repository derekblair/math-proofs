#!/usr/bin/env python3
# exp06 (native): exact-up-to-C_in SAT model of a (7,0) residue (F, m) with lazy C8 cuts (CEGAR).  Exploration, not a certificate yet.
# Model (WLOG, see k4d9/exp06/README): U = 7 with fixed G[U]; W' = union of chosen C-neighbourhoods X_x, |X_x| = m_x exactly,
# so |W'| <= sum m (rows without a C-edge are inactive/absent).  Vars: c[w][x] (C-edge), g[w][x] (G-edge, c -> g), h[a][b] (W-W G-edge).  Constraints:
#   deg_G(x) = deg_GU(x) + sum_w g[w][x] <= D;  deg_G(w) = sum_x g[w][x] + sum_b h[w][b] <= D;  every w has some C-edge;
#   strong clique for C-edges xa, yb (x != y, a != b): x~y in G[U] or g[b][x] or g[a][y] or h[a][b];
#   C8-free: lazily, every 8-cycle found in a model is forbidden.  SL is added as a redundant (proved) lemma.
#   Symmetry: rows (c,g) of consecutive W vertices are lexicographically non-increasing.
# C[U] (C_in) is never used, so UNSAT closes the residue for every C_in (C_in-free, monotone in m).
import sys, json, time, itertools
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def solve(GU, m, D, tlimit=300, verbose=False):
    U = 7; GUs = {tuple(sorted(e)) for e in GU}
    adjU = lambda x, y: tuple(sorted((x, y))) in GUs
    degU = [sum(1 for y in range(U) if y != x and adjU(x, y)) for x in range(U)]
    cap = [D - degU[x] for x in range(U)]
    N = sum(m)
    pool = IDPool(); cl = []
    c = [[pool.id(('c', w, x)) for x in range(U)] for w in range(N)]
    g = [[pool.id(('g', w, x)) for x in range(U)] for w in range(N)]
    h = {}
    for a in range(N):
        for b in range(a + 1, N): h[(a, b)] = h[(b, a)] = pool.id(('h', a, b))
    def card(lits, k, kind):
        enc = (CardEnc.atmost if kind == 'le' else CardEnc.atleast if kind == 'ge' else CardEnc.equals)(lits=lits, bound=k, vpool=pool, encoding=EncType.seqcounter if kind=='le' else EncType.totalizer)
        cl.extend(enc.clauses)
    for w in range(N):
        for x in range(U): cl.append([-c[w][x], g[w][x]])
        act = pool.id(('act', w))   # w is a real vertex of W' iff it has a C-edge; inactive rows carry no edges
        cl.append([-act] + [c[w][x] for x in range(U)])
        for x in range(U): cl.append([-c[w][x], act]); cl.append([-g[w][x], act])
        for b in range(N):
            if b != w: cl.append([-h[(w, b)], act])
        card([g[w][x] for x in range(U)] + [h[(w, b)] for b in range(N) if b != w], D, 'le')
    for x in range(U):
        card([c[w][x] for w in range(N)], m[x], 'eq')
        card([g[w][x] for w in range(N)], cap[x], 'le')
    for x, y in itertools.permutations(range(U), 2):
        if adjU(x, y) or x > y: continue
        for a in range(N):
            for b in range(N):
                if a == b: continue
                # C-edges xa, yb  (and ya, xb handled by the (b,a) order)
                cl.append([-c[a][x], -c[b][y], g[b][x], g[a][y], h[(a, b)]])
    # SL (proved lemma, redundant): for x !~ y, |{a: c[a][x] & !g[a][y]}| <= 2  or  |{b: c[b][y] & !g[b][x]}| <= 2
    for x, y in itertools.combinations(range(U), 2):
        if adjU(x, y): continue
        s = pool.id(('sl', x, y))
        for (p, q, sel) in ((x, y, s), (y, x, -s)):
            A = []
            for w in range(N):
                v = pool.id(('A', p, q, w)); A.append(v)
                cl.append([-c[w][p], g[w][q], v])
            enc = CardEnc.atmost(lits=A, bound=2, vpool=pool, encoding=EncType.seqcounter)
            for k in enc.clauses: cl.append(k + [-sel])
    # lex symmetry breaking on rows r_w = (c[w][0..6], g[w][0..6]) : r_w >= r_{w+1}
    for w in range(N - 1):
        A = c[w] + g[w]; B = c[w + 1] + g[w + 1]
        eq = [pool.id(('eq', w, i)) for i in range(len(A) + 1)]
        cl.append([eq[0]])
        for i in range(len(A)):
            # eq[i] -> (A[i] >= B[i]);  eq[i+1] <-> eq[i] & (A[i] == B[i])
            cl.append([-eq[i], A[i], -B[i]])
            cl.append([-eq[i], -A[i], -B[i], eq[i + 1]]); cl.append([-eq[i], A[i], B[i], eq[i + 1]])
    S = Cadical195(bootstrap_with=cl)
    t0 = time.time(); it = 0; cuts = 0
    while True:
        if time.time() - t0 > tlimit: S.delete(); return dict(status='TIMEOUT', iters=it, cuts=cuts, sec=round(time.time()-t0,1), N=N)
        it += 1
        if not S.solve(): S.delete(); return dict(status='UNSAT', iters=it, cuts=cuts, sec=round(time.time()-t0,1), N=N)
        M = set(l for l in S.get_model() if l > 0)
        # build graph on U + W
        n = U + N; adj = [0] * n; evar = {}
        for x, y in GUs: adj[x] |= 1 << y; adj[y] |= 1 << x
        for w in range(N):
            for x in range(U):
                if g[w][x] in M: adj[U + w] |= 1 << x; adj[x] |= 1 << (U + w); evar[(x, U + w)] = evar[(U + w, x)] = g[w][x]
            for b in range(w + 1, N):
                if h[(w, b)] in M: adj[U + w] |= 1 << (U + b); adj[U + b] |= 1 << (U + w); evar[(U + w, U + b)] = evar[(U + b, U + w)] = h[(w, b)]
        cyc = find_c8s(n, adj, limit=200)
        if not cyc:
            S.delete(); return dict(status='SAT', iters=it, cuts=cuts, sec=round(time.time()-t0,1), N=N, model=sorted(M)[:0])
        for cy in cyc:
            lits = [-evar[(cy[i], cy[(i + 1) % 8])] for i in range(8) if (cy[i], cy[(i + 1) % 8]) in evar]
            S.add_clause(lits); cuts += 1

def find_c8s(n, adj, limit=200):
    out = []; seen = set()
    for st in range(n):
        stack = [(st, [st], 1 << st)]
        while stack:
            x, path, mask = stack.pop()
            if len(path) == 8:
                if (adj[x] >> st) & 1:
                    key = frozenset(frozenset((path[i], path[(i+1)%8])) for i in range(8))
                    if key not in seen:
                        seen.add(key); out.append(path)
                        if len(out) >= limit: return out
                continue
            rem = adj[x] & ~mask & ~((1 << (st + 1)) - 1)
            while rem:
                l = rem & -rem; y = l.bit_length() - 1; rem ^= l
                stack.append((y, path + [y], mask | l))
    return out

if __name__ == '__main__':
    orbs = json.load(open(sys.argv[1])); D = int(sys.argv[2]); out = sys.argv[3]; tl = float(sys.argv[4]) if len(sys.argv) > 4 else 300
    done = set()
    try:
        for l in open(out): done.add(json.loads(l)['idx'])
    except FileNotFoundError: pass
    with open(out, 'a') as fo:
        for i, o in enumerate(orbs):
            if i in done or o.get('g', 0) != 0: continue
            r = solve(o['GU_edges'], o['m'], D, tl); r.update(idx=i, F_id=o['F_id'], m=o['m'])
            fo.write(json.dumps(r) + '\n'); fo.flush(); print(i, r['status'], r['iters'], r['cuts'], r['sec'], flush=True)
