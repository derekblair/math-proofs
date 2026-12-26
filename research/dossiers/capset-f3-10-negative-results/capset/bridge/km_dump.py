# [HP] copy of Neon's km_parity_test.py with hypergraph dump (DUMP global)
"""Fast Kramer-Mesner parity-code signed-support cap search in PG(n-1, 3)."""
import sys, itertools, time, random
sys.path.insert(0, '/workspace/research/HIGHPROFILE/refs/capset-constructions/code')
from hill import DESIGN as HD
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

def popcnt(x): return x.bit_count()

def rref_masks(masks):
    basis = []
    for m in masks:
        x = m
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1: x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return basis

def code_from_basis(basis):
    cw = [0]
    for b in basis:
        cw += [c ^ b for c in cw]
    return cw

def solve_km_fast(name, n, basis, gen_perms, max_rc2_M=35):
    t0 = time.time()
    C = code_from_basis(basis)
    assert all(popcnt(c) % 2 == 0 for c in C), "Even-weight code required for PG"
    d_orbits = []; d_idx = {}; by_S = {}
    for S in range(1, 1<<n):
        sb = rref_masks([c for c in C if (c & S) == c and c != 0])
        rS = len(sb)
        pg_sz = 1 << (popcnt(S) - rS - 1)
        by_S[S] = []
        for synd in range(1 << rS):
            oid = len(d_orbits)
            d_orbits.append((S, sb, synd, pg_sz))
            d_idx[(S, synd)] = oid
            by_S[S].append(oid)

    def perm_mask(m, p):
        res = 0
        for i in range(n):
            if (m >> i) & 1: res |= (1 << p[i])
        return res

    # Verify generators preserve C!
    Cset = set(C)
    for p in gen_perms:
        for b in basis:
            assert perm_mask(b, p) in Cset, f"{name}: generator does not preserve code C!"

    Csub = {}
    synd_val = []
    for oid, (S, sb, synd, _) in enumerate(d_orbits):
        if S not in Csub:
            Csub[S] = code_from_basis(sb)
        d = {}
        for c in Csub[S]:
            val = 0; x = c
            for ib, b in enumerate(sb):
                if (x >> (b.bit_length()-1)) & 1:
                    x ^= b; val ^= (synd >> ib) & 1
            d[c] = val
        synd_val.append(d)

    inv_perms = []
    for p in gen_perms:
        ip = [0]*n
        for i, v in enumerate(p): ip[v] = i
        inv_perms.append(ip)

    parent = list(range(len(d_orbits)))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for oid, (S, sb, synd, _) in enumerate(d_orbits):
        sv = synd_val[oid]
        for p, ip in zip(gen_perms, inv_perms):
            S2 = perm_mask(S, p)
            sb2 = d_orbits[d_idx[(S2, 0)]][1]
            synd2 = 0
            for j, c2 in enumerate(sb2):
                if sv[perm_mask(c2, ip)]: synd2 |= (1 << j)
            ra, rb = find(oid), find(d_idx[(S2, synd2)])
            if ra != rb: parent[ra] = rb

    groups = {}
    for oid in range(len(d_orbits)):
        groups.setdefault(find(oid), []).append(oid)
    g_orbits = list(groups.values())
    d2g_raw = {}
    for gid, go in enumerate(g_orbits):
        for o in go: d2g_raw[o] = gid

    def d_collide(o1, o2, o3):
        S1 = d_orbits[o1][0]; S2 = d_orbits[o2][0]; S3 = d_orbits[o3][0]
        I12 = (S1 & S2) & ~S3; I13 = (S1 & S3) & ~S2; I23 = (S2 & S3) & ~S1
        sv1 = synd_val[o1]; sv2 = synd_val[o2]; sv3 = synd_val[o3]
        for c1, v1 in sv1.items():
            for c2, v2 in sv2.items():
                c3 = c1 ^ c2
                v3 = sv3.get(c3)
                if v3 is not None:
                    if (v1 ^ v2 ^ v3) != ((popcnt(c1 & I12) + popcnt(c1 & I13) + popcnt(c2 & I23)) & 1):
                        return False
        return True

    nG = len(g_orbits)
    self_bad = [False]*nG
    pair_bad = set()
    triple_bad = set()
    for g1, go1 in enumerate(g_orbits):
        o1 = go1[0]
        S1 = d_orbits[o1][0]
        for o2 in range(len(d_orbits)):
            g2 = d2g_raw[o2]
            if g2 < g1: continue
            S2 = d_orbits[o2][0]
            base = S1 ^ S2
            inter = S1 & S2
            sub = inter
            while True:
                S3 = base | sub
                if S3 != 0:
                    for o3 in by_S[S3]:
                        g3 = d2g_raw[o3]
                        if g3 < g2: continue
                        if o1 == o2 == o3: continue
                        if d_collide(o1, o2, o3):
                            if g1 == g2 == g3:
                                self_bad[g1] = True
                            elif g1 == g2:
                                pair_bad.add((g1, g3))
                            elif g2 == g3:
                                pair_bad.add((g1, g2))
                            else:
                                triple_bad.add((g1, g2, g3))
                if sub == 0: break
                sub = (sub - 1) & inter

    cap_ids = [g for g in range(nG) if not self_bad[g]]
    old2new = {g:i for i,g in enumerate(cap_ids)}
    M = len(cap_ids)
    weights = [sum(d_orbits[o][3] for o in g_orbits[g]) for g in cap_ids]
    p_edges = [(old2new[a], old2new[b]) for a,b in pair_bad if a in old2new and b in old2new]
    pset = set(p_edges)
    t_edges = [(old2new[a], old2new[b], old2new[c]) for a,b,c in triple_bad
               if a in old2new and b in old2new and c in old2new
               and (old2new[a], old2new[b]) not in pset
               and (old2new[a], old2new[c]) not in pset
               and (old2new[b], old2new[c]) not in pset]
    t_build = time.time() - t0
    if DUMP:
        with open(DUMP,'w') as fo:
            fo.write(f"{M} {len(p_edges)+len(t_edges)}\n"+' '.join(map(str,weights))+'\n')
            for a,b in p_edges: fo.write(f"2 {a} {b}\n")
            for a,b,c in t_edges: fo.write(f"3 {a} {b} {c}\n")
        import pickle
        pickle.dump({'n':n,'basis':basis,'d_orbits':d_orbits,'g_orbits':g_orbits,'cap_ids':cap_ids},open(DUMP+'.pkl','wb'))
        print(name,'nG',nG,'M',M,'p',len(p_edges),'t',len(t_edges),'sumw',sum(weights),flush=True)
        return
    if M <= max_rc2_M:
        wcnf = WCNF()
        for i in range(M): wcnf.append([i+1], weight=weights[i])
        for a,b in p_edges: wcnf.append([-(a+1), -(b+1)])
        for a,b,c in t_edges: wcnf.append([-(a+1), -(b+1), -(c+1)])
        with RC2(wcnf) as rc2:
            mod = rc2.compute()
            sel = [i for i in range(M) if mod[i] > 0]
            val = sum(weights[i] for i in sel)
            ws = sorted([weights[i] for i in sel], reverse=True)
            print(f"{name:30s}: tot={nG:4d}, M={M:4d}, p={len(p_edges):5d}, t={len(t_edges):6d}, b={t_build:.1f}s | EXACT PG={val:4d} (AG={2*val:4d}) [{time.time()-t0:.1f}s] w={ws[:8]}", flush=True)
    else:
        padj = [set() for _ in range(M)]
        for a,b in p_edges: padj[a].add(b); padj[b].add(a)
        tadj = [[] for _ in range(M)]
        for a,b,c in t_edges:
            tadj[a].append((b,c)); tadj[b].append((a,c)); tadj[c].append((a,b))
        rng = random.Random(42)
        best = (0, [])
        order = sorted(range(M), key=lambda i: -weights[i])
        for r in range(80):
            S = set()
            ord2 = order[:]
            if r > 0: rng.shuffle(ord2)
            def fill(S):
                for u in ord2:
                    if u in S or (padj[u] & S): continue
                    if all(not (a in S and b in S) for a,b in tadj[u]): S.add(u)
                return S
            S = fill(S); cur = sum(weights[u] for u in S)
            for it in range(250):
                S2 = set(S)
                for _ in range(rng.randint(1, 5)):
                    if S2: S2.discard(rng.choice(list(S2)))
                rng.shuffle(ord2)
                S2 = fill(S2); v2 = sum(weights[u] for u in S2)
                if v2 >= cur:
                    S, cur = S2, v2
                    if cur > best[0]: best = (cur, sorted([weights[u] for u in S], reverse=True))
        print(f"{name:30s}: tot={nG:4d}, M={M:4d}, p={len(p_edges):5d}, t={len(t_edges):6d}, b={t_build:.1f}s | ILS   PG={best[0]:4d} (AG={2*best[0]:4d}) [{time.time()-t0:.1f}s] w={best[1][:8]}", flush=True)

edges = [(i,j) for i in range(5) for j in range(i+1, 5)]
eidx = {e:k for k,e in enumerate(edges)}
def vp2ep(vp): return [eidx[tuple(sorted((vp[i], vp[j])))] for (i,j) in edges]

cut_basis = [sum(1<<eidx[tuple(sorted((v, u)))] for u in range(5) if u != v) for v in range(4)]
def cyc_mask(vs):
    m = 0
    for i in range(len(vs)): m |= 1 << eidx[tuple(sorted((vs[i], vs[(i+1)%len(vs)])))]
    return m
evcyc_basis = rref_masks([cyc_mask([0,1,2,3]), cyc_mask([0,1,2,4]), cyc_mask([0,1,3,4]), cyc_mask([0,2,3,4]), cyc_mask([1,2,3,4]), cyc_mask([0,1,4,2])])
pair_basis = [0b0000001111, 0b0000110011, 0b0011000011, 0b1100000011]
hh_basis = [0b0000111111, 0b1111110000]

# A5 on 6 points {0..5} preserving Hill DESIGN: find 2 generators!
Dset = {tuple(sorted(x-1 for x in b)) for b in HD}
A5_6 = [list(p) for p in itertools.permutations(range(6)) if {tuple(sorted(p[x] for x in b)) for b in Dset} == Dset]
# Find order-5 and order-3 elements in A5_6 to generate all 60
def compose(p, q): return [p[q[i]] for i in range(len(p))]
def gen_group(gens, n):
    seen = {tuple(range(n))}
    q = [tuple(range(n))]
    while q:
        cur = q.pop()
        for g in gens:
            nxt = tuple(compose(g, cur))
            if nxt not in seen: seen.add(nxt); q.append(nxt)
    return seen
a5_gens = None
for g1 in A5_6[1:]:
    for g2 in A5_6[1:]:
        if len(gen_group([g1, g2], 6)) == 60:
            a5_gens = [g1, g2]; break
    if a5_gens: break
assert a5_gens is not None

# S4xA5 on 0..3 and 4..9 (where bits 4..9 = 0b1111110000)
s4_gens = [[1,0,2,3], [1,2,3,0]]
d8_gens = [[1,2,3,0], [3,2,1,0]]
s4a5_gens = [g + [4,5,6,7,8,9] for g in s4_gens] + [[0,1,2,3] + [4+x for x in g] for g in a5_gens]
d8a5_gens = [g + [4,5,6,7,8,9] for g in d8_gens] + [[0,1,2,3] + [4+x for x in g] for g in a5_gens]
# Also C2^2 x A5 on (0..3) and (4..9)!
v4a5_gens = [[1,0,3,2,4,5,6,7,8,9], [2,3,0,1,4,5,6,7,8,9]] + [[0,1,2,3] + [4+x for x in g] for g in a5_gens]

# Hill+Hill [10,2,6] on (0..3), (4..5), (6..9): S4 x S2 x S4 generators!
hh_s4s2s4 = [
    [1,0,2,3,4,5,6,7,8,9], [1,2,3,0,4,5,6,7,8,9],
    [0,1,2,3,5,4,6,7,8,9],
    [0,1,2,3,4,5,7,6,8,9], [0,1,2,3,4,5,7,8,9,6],
    [6,7,8,9,4,5,0,1,2,3], # swap the two 4-blocks!
]
hh_d8s2d8 = [
    [1,2,3,0,4,5,6,7,8,9], [3,2,1,0,4,5,6,7,8,9],
    [0,1,2,3,5,4,6,7,8,9],
    [0,1,2,3,4,5,7,8,9,6], [0,1,2,3,4,5,9,8,7,6],
    [6,7,8,9,4,5,0,1,2,3],
]

DUMP=None
if __name__ == '__never__':
    solve_km_fast("K5 cut [10,4,4] + S5", 10, cut_basis, [vp2ep([1,0,2,3,4]), vp2ep([1,2,3,4,0])])
    solve_km_fast("K5 cut [10,4,4] + A5", 10, cut_basis, [vp2ep([1,2,0,3,4]), vp2ep([1,2,3,4,0])])
    solve_km_fast("K5 cut [10,4,4] + F20", 10, cut_basis, [vp2ep([1,2,3,4,0]), vp2ep([0,2,4,1,3])])
    solve_km_fast("K5 cut [10,4,4] + D10", 10, cut_basis, [vp2ep([1,2,3,4,0]), vp2ep([0,4,3,2,1])])
    solve_km_fast("K5 evcyc [10,5,4] + S5", 10, evcyc_basis, [vp2ep([1,0,2,3,4]), vp2ep([1,2,3,4,0])])
    solve_km_fast("K5 evcyc [10,5,4] + F20", 10, evcyc_basis, [vp2ep([1,2,3,4,0]), vp2ep([0,2,4,1,3])])
    solve_km_fast("5-pairs [10,4,4] + S5", 10, pair_basis, [[2,3,0,1,4,5,6,7,8,9],[2,3,4,5,6,7,8,9,0,1]])
    solve_km_fast("5-pairs [10,4,4] + F20", 10, pair_basis, [[2,3,4,5,6,7,8,9,0,1],[0,1,4,5,8,9,2,3,6,7]])
    solve_km_fast("Hill+Hill [10,2,6] + S4x2xS4.2", 10, hh_basis, hh_s4s2s4)
    solve_km_fast("Hill+Hill [10,2,6] + D8x2xD8.2", 10, hh_basis, hh_d8s2d8)
    solve_km_fast("Edel [10,1,6] + S4xA5", 10, [0b1111110000], s4a5_gens)
    solve_km_fast("Edel [10,1,6] + D8xA5", 10, [0b1111110000], d8a5_gens)
    solve_km_fast("Edel [10,1,6] + V4xA5", 10, [0b1111110000], v4a5_gens)
    solve_km_fast("Full C=0 + F20 (K5)", 10, [], [vp2ep([1,2,3,4,0]), vp2ep([0,2,4,1,3])])
