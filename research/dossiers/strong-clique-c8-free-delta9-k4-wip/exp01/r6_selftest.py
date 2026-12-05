# exp02: R6 (W-pair C8 + per-Q-vertex spare) added to wcheck; native copy of /tmp/k4d9/test_early_r2.py (Neon) core + full sweep; feasibility only, not a proof
# Neon brainstorm/plan, not a proof; native review pending
"""Test early-R2 pruning + Q-symmetry on (4,3) sample, inspect (4,3) node spikes, and count 10v e=22..25 for (2,5)."""

import itertools, os
import random
import collections
import subprocess
import time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9
GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"
ATLAS = {u: [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == u] for u in range(2, 8)}
CONN = {u: [g for _, g in ATLAS[u] if nx.is_connected(g)] for u in range(2, 8)}


print("\n=== 2. Test incremental early-R2 pruning on (4,3) stratified 84-vector sample ===")
def paths_k_q(q, cq, k):
    adj = [0] * q
    for a, b in cq: adj[a] |= (1 << b); adj[b] |= (1 << a)
    P = set()
    for s in range(q):
        stack = [(s, 1 << s, 1)]
        while stack:
            x, mask, d = stack.pop()
            if d == k:
                if s < x: P.add((s, x))
                continue
            rem = adj[x] & ~mask
            while rem:
                lsb = rem & -rem; y = lsb.bit_length() - 1; rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
    return P

def bounds_U(u, F, m, cap):
    c = {(x,y): max(0, min(m[x], m[y])-2) for x, y in itertools.combinations(range(u), 2) if (x,y) in F}
    r = {}
    for x, y in itertools.combinations(range(u), 2):
        best = c.get((x,y), 0)
        for v in range(u):
            if v in (x,y): continue
            k1 = (x,v) if x < v else (v,x); k2 = (y,v) if y < v else (v,y)
            if k1 in c and k2 in c: best = max(best, c[k1]+c[k2]-cap[v])
        r[(x,y)] = best
    return r

R6 = os.environ.get('R6','1') == '1'
def gen43_compare(F, m, q, cq, early_r2=False, node_limit=200000):
    NU = 4
    Fs = {tuple(sorted(e)) for e in F}
    cap = [D - sum(1 for e in itertools.combinations(range(NU), 2) if e not in Fs and x in e) for x in range(NU)]
    r = bounds_U(NU, Fs, m, cap)
    adjU = lambda a, b: (a, b) not in Fs if a < b else (b, a) not in Fs
    UP = {}
    for L in range(1, NU + 1):
        for seq in itertools.permutations(range(NU), L):
            for steps in itertools.product('ec', repeat=L - 1):
                if any(st == 'e' and not adjU(seq[i], seq[i+1]) for i, st in enumerate(steps)): continue
                rs = sorted(r[tuple(sorted((seq[i], seq[i+1])))] for i, st in enumerate(steps) if st == 'c')
                k = L + len(rs)
                if k > 7: continue
                s = min([rs[i] - (i + 1) for i in range(len(rs))], default=99)
                if s < 0: continue
                key = (seq[0], seq[-1], k)
                if s > UP.get(key, -1): UP[key] = s
    def bad_up(u, v, k, s): return k >= 1 and UP.get((u, v, k), -1) >= s

    degQ = [0] * q
    for a, b in cq: degQ[a] += 1; degQ[b] += 1
    PJ = {j: paths_k_q(q, cq, j) for j in range(2, min(q, 7) + 1)}
    # R6 (native, exp02): simple paths of C[Q] with <= 5 vertices, as (start, end, vertex mask, #vertices)
    adjq = [0] * q
    for a_, b_ in cq: adjq[a_] |= 1 << b_; adjq[b_] |= 1 << a_
    PATHS = []
    def _ext(st, x, mask, k):
        PATHS.append((st, x, mask, k))
        if k == 5: return
        rem = adjq[x] & ~mask
        while rem:
            l = rem & -rem; y = l.bit_length() - 1; rem ^= l
            _ext(st, y, mask | l, k + 1)
    for v_ in range(q): _ext(v_, v_, 1 << v_, 1)
    CONF = {}
    def r6_conf(S, T):
        # True if two distinct W-vertices a, b with N_Q(a) >= S, N_Q(b) >= T close a C8:
        # a - P1(s..t) - b - P2(t'..s') - a, P1, P2 vertex-disjoint C[Q]-paths, s != s' in S, t != t' in T, |P1| + |P2| = 6.
        key = (S, T)
        if key in CONF: return CONF[key]
        res = False
        P1s = [p for p in PATHS if (S >> p[0]) & 1 and (T >> p[1]) & 1]
        for (s1, t1, m1, k1) in P1s:
            k2 = 6 - k1
            if k2 < 1 or k2 > 5: continue
            for (t2, s2, m2, kk) in PATHS:
                if kk != k2 or (m1 & m2) or not ((T >> t2) & 1) or not ((S >> s2) & 1): continue
                if t2 == t1 or s2 == s1: continue
                res = True; break
            if res: break
        CONF[key] = res; return res
    R6STAT = [0]
    def pj(a, b, j):
        if j == 1: return a == b
        return a != b and ((a, b) if a < b else (b, a)) in PJ.get(j, ())

    r1_forb = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            mask = 0
            for j in range(1, min(q, 7) + 1):
                if not pj(a, b, j): continue
                for u in range(NU):
                    for v in range(NU):
                        if (u != v or 8 - j == 1) and bad_up(v, u, 8 - j, j):
                            mask |= (1 << (u * NU + v))
            r1_forb[a][b] = mask

    r2_forb = [[[0] * NU for _ in range(q)] for _ in range(NU)]
    for u in range(NU):
        for b in range(q):
            for v in range(NU):
                m_a = 0
                for a in range(q):
                    for j in range(1, min(q, 6) + 1):
                        if pj(a, b, j) and (u != v or 7 - j == 1) and bad_up(v, u, 7 - j, j + 1):
                            m_a |= (1 << a); break
                r2_forb[u][b][v] = m_a

    h7_adj = [0] * q
    if q >= 7:
        for a, b in PJ.get(7, ()): h7_adj[a] |= (1 << b); h7_adj[b] |= (1 << a)

    r3_conf = [[[0] * q for _ in range(NU)] for _ in range(NU)]
    for u in range(NU):
        for v in range(NU):
            for a in range(q):
                mb = 0
                for b in range(q):
                    for j in range(1, min(q, 5) + 1):
                        if pj(a, b, j) and (u != v or 6 - j == 1) and bad_up(v, u, 6 - j, j + 2):
                            mb |= (1 << b); break
                r3_conf[u][v][a] = mb

    order = sorted(range(q), key=lambda a: -degQ[a])
    pos = {a: i for i, a in enumerate(order)}
    # Edges ordered by max(pos[a], pos[b]) so we know which edges are already decided at depth i!
    edges_decided_at = [[] for _ in range(q + 1)]
    for a, b in cq:
        d_at = max(pos[a], pos[b]) + 1
        edges_decided_at[d_at].append((a, b))
    # Cumulative edges decided at or before depth i
    edges_up_to = []
    acc = []
    for i in range(q + 1):
        acc = acc + edges_decided_at[i]
        edges_up_to.append(list(acc))

    cand_labs = []
    for a in range(q):
        cands = []
        self_f = r1_forb[a][a]
        for lm in range(1 << NU):
            if lm.bit_count() + degQ[a] > D: continue
            ok = True
            for u in range(NU):
                if not ((lm >> u) & 1): continue
                for v in range(NU):
                    if ((lm >> v) & 1) and ((self_f >> (u * NU + v)) & 1): ok = False; break
                if not ok: break
            if ok: cands.append(lm)
        cand_labs.append(cands)

    def pair_ok(a, la, b, lb):
        f_ab = r1_forb[a][b]
        if not f_ab: return True
        for u in range(NU):
            if not ((la >> u) & 1): continue
            for v in range(NU):
                if ((lb >> v) & 1) and ((f_ab >> (u * NU + v)) & 1): return False
        return True

    lam = [0] * q; cnt = [0] * NU
    bmask_cur = [0] * NU
    nodes = 0; leaves = 0; aborted = False

    def wcheck():
        nonlocal leaves
        leaves += 1
        free = sum(D - lam[b].bit_count() - degQ[b] for b in range(q))
        Ssets = [None] * NU
        for u in range(NU):
            nW = m[u] - cnt[u]
            if nW <= 0: continue
            E_unc = [(a, b) for a, b in cq if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1)]
            bm = bmask_cur[u]
            for a, b in E_unc:
                if ((bm >> a) & 1) and ((bm >> b) & 1): return False
            allowed = ((1 << q) - 1) ^ bm
            adm = []
            def find_cov(ei, cur, blk):
                if ei == len(E_unc):
                    for prev in adm:
                        if (prev & cur) == prev: return
                    adm[:] = [prev for prev in adm if (cur & prev) != cur]
                    adm.append(cur); return
                a, b = E_unc[ei]
                if ((cur >> a) & 1) or ((cur >> b) & 1): find_cov(ei + 1, cur, blk); return
                if ((allowed >> a) & 1) and not ((blk >> a) & 1): find_cov(ei + 1, cur | (1 << a), blk | h7_adj[a])
                if ((allowed >> b) & 1) and not ((blk >> b) & 1): find_cov(ei + 1, cur | (1 << b), blk | h7_adj[b])
            find_cov(0, 0, 0)
            if not adm: return False
            if nW * min(S.bit_count() for S in adm) > free: return False
            Ssets[u] = (nW, adm)
        if R6:
            spare = [D - lam[b].bit_count() - degQ[b] for b in range(q)]
            for u in range(NU):
                if Ssets[u] is None: continue
                nW, adm = Ssets[u]
                types = [S for S in adm]
                selfc = [r6_conf(S, S) for S in types]
                def feas(i, left, sp, chosen):
                    if left == 0: return True
                    if i == len(types): return False
                    S = types[i]
                    if not any(r6_conf(S, T) or r6_conf(T, S) for T in chosen):
                        mx = 1 if selfc[i] else left
                        for c in range(min(mx, left), 0, -1):
                            ok = True; sp2 = list(sp); tmp = S
                            while tmp:
                                l = tmp & -tmp; b = l.bit_length() - 1; tmp ^= l
                                sp2[b] -= c
                                if sp2[b] < 0: ok = False; break
                            if ok and feas(i + 1, left - c, sp2, chosen + [S]): return True
                    return feas(i + 1, left, sp, chosen)
                if not feas(0, nW, spare, []):
                    R6STAT[0] += 1; return False
        for u in range(NU):
            if Ssets[u] is None: continue
            for v in range(u, NU):
                if Ssets[v] is None: continue
                if u == v and Ssets[u][0] < 2: continue
                if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                ok_pair = False
                for S in Ssets[u][1]:
                    cm = 0; tmp = S
                    while tmp: lsb = tmp & -tmp; cm |= r3_conf[u][v][lsb.bit_length()-1]; tmp ^= lsb
                    for T in Ssets[v][1]:
                        if not (T & cm): ok_pair = True; break
                    if ok_pair: break
                if not ok_pair: return False
        return True

    def rec(i):
        nonlocal nodes, leaves, aborted
        nodes += 1
        if nodes > node_limit: aborted = True; return False
        if i == q: return wcheck()
        # Early-R2 sound check: if for some u, even adding u to ALL remaining (q - i) vertices still leaves
        # nW = m[u] - (cnt[u] + q - i) >= 1, AND some already-decided edge (a,b) is uncovered by u AND both a,b are in bmask_cur[u]:
        # PRUNE IMMEDIATELY! (100% sound & monotone since bmask_cur only grows and decided edges stay uncovered!)
        if early_r2 and i > 0:
            rem_q = q - i
            for u in range(NU):
                if m[u] > cnt[u] + rem_q:
                    bm = bmask_cur[u]
                    for a, b in edges_up_to[i]:
                        if not ((lam[a] >> u) & 1) and not ((lam[b] >> u) & 1):
                            if ((bm >> a) & 1) and ((bm >> b) & 1):
                                leaves += 1
                                return False
        a = order[i]
        child_ok = 0
        for la in cand_labs[a]:
            over = False
            for u in range(NU):
                if ((la >> u) & 1) and cnt[u] + 1 > cap[u]: over = True; break
            if over: continue
            ok = True
            for pi in range(i):
                if not pair_ok(a, la, order[pi], lam[order[pi]]): ok = False; break
            if not ok: continue
            child_ok += 1
            lam[a] = la
            old_bm = list(bmask_cur)
            for u in range(NU):
                if (la >> u) & 1: cnt[u] += 1
                for v in range(NU):
                    if (la >> v) & 1: bmask_cur[u] |= r2_forb[u][a][v]
            if rec(i + 1): return True
            bmask_cur[:] = old_bm
            for u in range(NU):
                if (la >> u) & 1: cnt[u] -= 1
            if aborted: return False
        if child_ok == 0: leaves += 1
        return False

    found = rec(0)
    return ("LIMIT" if aborted else ("OPEN" if found else "CLOSED")), nodes, leaves

# Build exact same 84-vector sample as exp_hard_vecs.py (seed 42)
cyc4 = []
for L in range(3, 5):
    for S in itertools.combinations(range(4), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                c = (S[0],) + p
                cyc4.append((L, tuple((min(c[i], c[(i+1)%L]), max(c[i], c[(i+1)%L])) for i in range(L))))

def ext4_ok(F, m, cap):
    r = bounds_U(4, F, m, cap)
    for L, es in cyc4:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([r[e] for e in fe] + (sorted((r[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i+1 for i in range(nc)): return True
    return False

def qh_analyse_q(q, cq):
    if q < 7: return q, True
    P7 = paths_k_q(q, cq, 7); P6 = paths_k_q(q, cq, 6)
    p7_adj = [0]*q; p6_adj = [0]*q
    for a, b in P7: p7_adj[a] |= (1<<b); p7_adj[b] |= (1<<a)
    for a, b in P6: p6_adj[a] |= (1<<b); p6_adj[b] |= (1<<a)
    free = []
    def ef(v, cur, blk):
        free.append(cur)
        for u in range(v, q):
            if not ((blk>>u)&1): ef(u+1, cur|(1<<u), blk|p7_adj[u])
    ef(0, 0, 0)
    A = max(x.bit_count() for x in free)
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp: lsb = tmp & -tmp; nb |= p6_adj[lsb.bit_length()-1]; tmp ^= lsb
        p6_of.append(nb)
    def cov(m): return all(((m>>a)&1) or ((m>>b)&1) for a, b in cq)
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            if not (free[j] & nbS) and cov(S | free[j]): return A, True
    return A, False

Qs43 = []
for idx, g in enumerate(CONN[7]):
    e = g.number_of_edges()
    if 10 <= e <= 17: Qs43.append((f"C7_{e}_{idx}", 7, list(g.edges()), "7"))
for idx, g in enumerate(CONN[6]):
    e = g.number_of_edges()
    if 10 <= e <= 15: Qs43.append((f"C6_{e}_{idx}", 6, list(g.edges()), "6"))
for i5, g5 in enumerate(CONN[5]):
    for i3, g3 in enumerate(CONN[3]):
        e = g5.number_of_edges() + g3.number_of_edges()
        if 10 <= e <= 13: Qs43.append((f"D53_{e}_{i5}_{i3}", 8, list(g5.edges())+[(a+5,b+5) for a,b in g3.edges()], "5+3"))
for i5, g5 in enumerate(CONN[5]):
    e = g5.number_of_edges() + 1
    if 10 <= e <= 11: Qs43.append((f"D52_{e}_{i5}", 7, list(g5.edges())+[(5,6)], "5+2"))

all_orbits_43 = collections.defaultdict(list)
for e in range(10, 17):
    by_F = collections.defaultdict(list)
    for gi, g in ATLAS[4]:
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(4)]
        cap = [min(D, D - 3 + dF[x]) for x in range(4)]
        need = 43 - (6 - len(F)) - e
        if sum(cap) < need: continue
        auts = [p for p in itertools.permutations(range(4)) if all(g.has_edge(p[a], p[b]) == g.has_edge(a, b) for a, b in itertools.combinations(range(4), 2))]
        seen = set()
        for m in itertools.product(*[range(c+1) for c in cap]):
            if sum(m) == need and not ext4_ok(F, m, cap):
                canon = min(tuple(m[p[i]] for i in range(4)) for p in auts)
                if canon not in seen: seen.add(canon); by_F[gi].append((F, canon))
    for name, q, cq, shape in Qs43:
        if len(cq) != e: continue
        A, pok = qh_analyse_q(q, cq)
        for gi, vecs in by_F.items():
            if (not pok) and all(max(m) > A for _, m in vecs): continue
            for F, m in vecs:
                all_orbits_43[e].append((name, q, cq, shape, gi, F, m))



import random as _r
def build(q, cq):
    adjq=[0]*q
    for a_,b_ in cq: adjq[a_]|=1<<b_; adjq[b_]|=1<<a_
    PATHS=[]
    def _ext(st,x,mask,k):
        PATHS.append((st,x,mask,k))
        if k==5: return
        rem=adjq[x]&~mask
        while rem:
            l=rem&-rem; y=l.bit_length()-1; rem^=l; _ext(st,y,mask|l,k+1)
    for v_ in range(q): _ext(v_,v_,1<<v_,1)
    def conf(S,T):
        for (s1,t1,m1,k1) in PATHS:
            if not((S>>s1)&1 and (T>>t1)&1): continue
            k2=6-k1
            if k2<1 or k2>5: continue
            for (t2,s2,m2,kk) in PATHS:
                if kk!=k2 or (m1&m2) or not((T>>t2)&1) or not((S>>s2)&1) or t2==t1 or s2==s1: continue
                return True
        return False
    return conf
def has_c8(n, adj):
    for st in range(n):
        stack=[(st,1<<st,1)]
        while stack:
            x,mask,k=stack.pop()
            for y in range(n):
                if not (adj[x]>>y)&1: continue
                if k==8 and y==st: return True
                if k<8 and not (mask>>y)&1 and y>st: stack.append((y,mask|1<<y,k+1))
    return False
rng=_r.Random(7); bad=0; pos=0; tested=0
for name,q,cq,shape in Qs43[::3]:
    conf=build(q,cq)
    for _ in range(40):
        S=rng.randrange(1,1<<q); T=rng.randrange(1,1<<q)
        c=conf(S,T); tested+=1
        if c:
            pos+=1; n=q+2; adj=[0]*n
            for a_,b_ in cq: adj[a_]|=1<<b_; adj[b_]|=1<<a_
            for v in range(q):
                if (S>>v)&1: adj[q]|=1<<v; adj[v]|=1<<q
                if (T>>v)&1: adj[q+1]|=1<<v; adj[v]|=1<<(q+1)
            if not has_c8(n,adj): bad+=1
print("R6 conflict self-test: tested",tested,"conflicts",pos,"conflicts without a real C8",bad)

