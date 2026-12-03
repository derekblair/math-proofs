# Neon critique of a plan, not a proof; native review pending
"""Quick 5s verification:
  1. Verify per-vertex-cap R5' rule closes the sole (4,3) OPEN vector (Q=K_{2,5}, F=K3+K1, m=(6,8,8,8)).
  2. Compute exact (4,3) leaf/job/module impact of removing the 3 SC-cut-killed {5,3} Q's,
     and exact packed-per-(Q,F) module count (PtR + Up + Ctx + Part + Main) on all 4,888 orbits!
"""

import itertools
import math
import sys
from collections import defaultdict
import networkx as nx
sys.path.insert(0, "/tmp/k4d9crit")
import crit3a_cell43 as c3

# 1. Verify R5' (per-vertex free-degree check) closes Q = K_{2,5}, F = K3+K1, m = (6,8,8,8)
cq = [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6)]
F = frozenset([(1,2),(1,3),(2,3)])
cap = (6, 8, 8, 8)
m = (6, 8, 8, 8)
q = 7
qi = c3.precompute_q(q, cq)
UP = c3.compute_up_table(F, m, cap)

# Test R5' inside wcheck:
# For a given u with nW = m[u] - cnt[u] >= 2:
# Let self_ok = [S in adm(u) with compat(u, S, u, S)].
# Every vertex w in W(u) must use some S in adm(u).
# If at most one w can use a non-self_ok cover? Wait: if S in adm(u) is NOT self_ok, at most ONE w in W(u) can use S!
# Even simpler: if every S in self_ok contains some vertex v in Q with free_v = 9 - popc(lam[v]) - degQ[v],
# then the total number of w in W(u) that can use ANY S in self_ok is bounded by:
#   sum_{S in self_ok} (how many can use S) — even simpler sound check:
#   if for every S in adm(u) with compat(u, S, u, S), there is a SINGLE vertex v0 in intersection(self_ok) with free_v0 + 1 < nW
#   AND NO two non-self_ok covers are mutually compatible (or just: max # of w's using covers in self_ok is <= min_{v in inter(self_ok)} free_v,
#   and if ALL pairs (S1, S2) with S1 not in self_ok or S2 not in self_ok... wait: just check if max_k = sum of capacities over compatible cliques < nW)!
# Specifically: on a single vertex u, if NO pair (S, T) with S, T in (adm(u) \ self_ok) is compatible,
# then at most ONE w in W(u) can avoid self_ok, so at least (nW - 1) vertices of W(u) MUST use self_ok;
# if vertex v belongs to EVERY S in self_ok, then free_v >= nW - 1 is NECESSARY! (100% sound, 5 lines of Lean!)
def solve_k25_with_r5prime():
    degQ, ptab, h7_adj, order, edges_up_to, cand_labs = qi
    def bad_up(u, v, k, s): return k >= 1 and UP.get((u, v, k), -1) >= s
    r1_forb = [[0]*q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            pm = ptab[a][b]; fm = 0
            for j in range(1, 8):
                if not ((pm>>j)&1) or (j==1 and a!=b) or (j>1 and a==b): continue
                for u in range(4):
                    for v in range(4):
                        if (u!=v or 8-j==1) and bad_up(v, u, 8-j, j): fm |= 1<<(u*4+v)
            r1_forb[a][b] = fm
    r2_forb = [[[0]*4 for _ in range(q)] for _ in range(4)]
    for u in range(4):
        for b in range(q):
            for v in range(4):
                ma = 0
                for a in range(q):
                    pm = ptab[a][b]
                    for j in range(1, 7):
                        if not ((pm>>j)&1) or (j==1 and a!=b) or (j>1 and a==b): continue
                        if (u!=v or 7-j==1) and bad_up(v, u, 7-j, j+1): ma |= 1<<a; break
                r2_forb[u][b][v] = ma
    r3_conf = [[[0]*q for _ in range(4)] for _ in range(4)]
    for u in range(4):
        for v in range(4):
            for a in range(q):
                mb = 0
                for b in range(q):
                    pm = ptab[a][b]
                    for j in range(1, 6):
                        if not ((pm>>j)&1) or (j==1 and a!=b) or (j>1 and a==b): continue
                        if (u!=v or 6-j==1) and bad_up(v, u, 6-j, j+2): mb |= 1<<b; break
                r3_conf[u][v][a] = mb
    def compat(u, S, v, T):
        rc = r3_conf[u][v]
        cm = 0
        for a in range(q):
            if (S>>a)&1: cm |= rc[a]
        return (T & cm) == 0
    cands = []
    for a in range(q):
        fm = r1_forb[a][a]
        cands.append([la for la in cand_labs[a] if not any(((la>>u)&1) and ((la>>v)&1) and ((fm>>(u*4+v))&1) for u in range(4) for v in range(4))])
    def pair_ok(a, la, b, lb):
        fm = r1_forb[a][b]
        return not any(((la>>u)&1) and ((lb>>v)&1) and ((fm>>(u*4+v))&1) for u in range(4) for v in range(4))
    lam = [0]*q; cnt = [0]*4
    nodes = 0; leaves = 0; r5p_kills = 0
    def dfs(i):
        nonlocal nodes, leaves, r5p_kills
        nodes += 1
        if i == q:
            leaves += 1
            free_v = [9 - lam[b].bit_count() - degQ[b] for b in range(q)]
            free = sum(free_v)
            Ssets = [None]*4
            for u in range(4):
                nW = m[u] - cnt[u]
                if nW <= 0: continue
                bm = 0
                for b in range(q):
                    for v in range(4):
                        if (lam[b]>>v)&1: bm |= r2_forb[u][b][v]
                E_unc = [(a,b) for a,b in cq if not ((lam[a]>>u)&1) and not ((lam[b]>>u)&1)]
                allowed = ((1<<q)-1) ^ bm
                adm = []
                def fc(ei, cur, blk):
                    if ei == len(E_unc):
                        if not any((p & cur)==p for p in adm):
                            adm[:] = [p for p in adm if (cur & p)!=cur]
                            adm.append(cur)
                        return
                    a, b = E_unc[ei]
                    if ((cur>>a)&1) or ((cur>>b)&1): fc(ei+1, cur, blk); return
                    if ((allowed>>a)&1) and not ((blk>>a)&1): fc(ei+1, cur|(1<<a), blk|h7_adj[a])
                    if ((allowed>>b)&1) and not ((blk>>b)&1): fc(ei+1, cur|(1<<b), blk|h7_adj[b])
                fc(0, 0, 0)
                if not adm or nW * min(S.bit_count() for S in adm) > free: return False
                # NEW R5' check: if nW >= 2, partition adm into self_ok and non_self
                if nW >= 2:
                    self_ok = [S for S in adm if compat(u, S, u, S)]
                    non_self = [S for S in adm if not compat(u, S, u, S)]
                    if not self_ok:
                        # No cover can be used twice! Check if clique in compat graph has size >= nW (here just check <= len(non_self))
                        if len(non_self) < nW: r5p_kills += 1; return False
                    else:
                        # Sound upper bound: at most len(non_self) vertices can avoid self_ok (actually at most alpha/clique of non_self,
                        # and if no two in non_self are compatible, at most 1!).
                        max_non = 0 if not non_self else (1 if not any(compat(u, non_self[x], u, non_self[y]) for x in range(len(non_self)) for y in range(x+1, len(non_self))) else len(non_self))
                        need_self = nW - max_non
                        if need_self > 0:
                            inter = (1 << q) - 1
                            for S in self_ok: inter &= S
                            for b in range(q):
                                if ((inter >> b) & 1) and free_v[b] < need_self:
                                    r5p_kills += 1; return False
                Ssets[u] = (nW, adm)
            for u in range(4):
                if Ssets[u] is None: continue
                for v in range(u, 4):
                    if Ssets[v] is None: continue
                    if u == v and Ssets[u][0] < 2: continue
                    if u != v and max(Ssets[u][0], Ssets[v][0]) < 2: continue
                    if not any(compat(u, S, v, T) for S in Ssets[u][1] for T in Ssets[v][1]): return False
            return True
        a = order[i]
        for la in cands[a]:
            if any(((la>>u)&1) and cnt[u]+1 > cap[u] for u in range(4)): continue
            if any(not pair_ok(a, la, order[pi], lam[order[pi]]) for pi in range(i)): continue
            lam[a] = la
            for u in range(4): cnt[u] += (la>>u)&1
            if dfs(i + 1): return True
            for u in range(4): cnt[u] -= (la>>u)&1
        return False
    found = dfs(0)
    print(f"K_{{2,5}} with R5' (per-vertex free-degree check): {'OPEN' if found else 'CLOSED'}, nodes={nodes}, leaves={leaves}, r5p_kills={r5p_kills}")

solve_k25_with_r5prime()

# 2. Exact (4,3) module counts (also excluding the 3 SC-cut-killed 5+3 graphs)
# Identify which Q_list 5+3 graphs are SC-cut-killed!
def sc_cut_53(cq):
    g5 = nx.Graph(); g5.add_nodes_from(range(5)); g5.add_edges_from([(a,b) for a,b in cq if a<5 and b<5])
    g3 = nx.Graph(); g3.add_nodes_from(range(3)); g3.add_edges_from([(a-5,b-5) for a,b in cq if a>=5 and b>=5])
    # P3+P5 or P4+P4: in g3 (3v), max path has 3 vertices (edge-len 2) => needs g5 to have P5 (edge-len 4) for ALL pairs!
    # Wait: g3 = K3 has edge-len 2 between ALL pairs; g5 has edge-len 4 (Hamilton path) between ALL pairs iff g5 is Hamilton-connected!
    # On 5v, Hamilton-connected graphs are K5 (e=10), K5-e (e=9), K5-2e(matching) (e=8) -> 3 graphs!
    if g3.number_of_edges() != 3: return False
    adj = [list(g5.neighbors(i)) for i in range(5)]
    for u, v in itertools.combinations(range(5), 2):
        # check 5-vertex path u..v
        ok = False
        st = [(u, 1<<u, 1)]
        while st:
            x, mk, d = st.pop()
            if d == 5:
                if x == v: ok = True; break
                continue
            for y in adj[x]:
                if not ((mk>>y)&1): st.append((y, mk|(1<<y), d+1))
        if not ok: return False
    return True

sc_killed_q = {q_idx for q_idx, (sh, q, cq, e) in enumerate(c3.Q_list) if sh == "5+3" and sc_cut_53(cq)}
print(f"\nSC-cut-killed {{5,3}} Q indices ({len(sc_killed_q)}): {sorted(sc_killed_q)}")

# Re-aggregate leaves per (Q, F) job and per vector (with & without SC-cut 5+3 exclusion)
job_leaves = defaultdict(int)
vec_leaves = []
tot_lv_all = 0; tot_lv_nosc = 0; tot_full_nosc = 0
open_qs_nosc = set(); open_jobs_nosc = set(); open_fm_nosc = set()
for (e, shape, q_idx, q, cq, gi, F, cap, m) in c3.open_jobs:
    st, nd, ec, er2, lr2, fl = c3.solve_vec(q, cq, c3.q_data[q_idx], F, cap, m, c3.up_cache[(F, m)])
    lv = er2 + lr2 + fl
    tot_lv_all += lv
    if q_idx in sc_killed_q: continue
    tot_lv_nosc += lv; tot_full_nosc += fl
    open_qs_nosc.add((q_idx, q))
    open_jobs_nosc.add((q_idx, gi))
    open_fm_nosc.add((gi, m))
    job_leaves[(q_idx, gi)] += lv
    vec_leaves.append(lv)

print(f"Without 3 SC-cut {{5,3}} Qs:")
print(f"  open Qs = {len(open_qs_nosc)}, open (Q,F) jobs = {len(open_jobs_nosc)}, open orbit vecs = {len(vec_leaves)}, unique (F,m) = {len(open_fm_nosc)}")
print(f"  total leaves = {tot_lv_nosc} (vs {tot_lv_all} with all 5+3), full leaves = {tot_full_nosc}")
# Count modules under 3 packing architectures (cap=80 leaves/part):
# Arch A (K4D10G per-vector): sum(q + 1(Up) + 1(Ctx) + 1(Main) + ceil(lv/80))
arch_a = sum(7 + 3 + max(1, math.ceil(lv / 80)) for lv in vec_leaves)
# Arch B (shared PtR per Q + shared Up per (F,m) + per-vector Ctx + packed Part per (Q,F) at 80 leaves + per-job Main):
ptr_mods = sum(q for _, q in open_qs_nosc)
up_mods = len(open_fm_nosc)
ctx_per_vec = len(vec_leaves)
part_packed_80 = sum(max(1, math.ceil(lv / 80)) for lv in job_leaves.values())
part_per_vec_80 = sum(max(1, math.ceil(lv / 80)) for lv in vec_leaves)
job_mains = len(open_jobs_nosc)
print(f"  Boilerplate components: shared PtR={ptr_mods}, shared Up={up_mods}, Ctx(1/vec)={ctx_per_vec}, Main(1/job)={job_mains}")
print(f"  Parts (at <=80 lv/mod): per-vec={part_per_vec_80}, packed-per-(Q,F)={part_packed_80}")
print(f"  TOTAL V-modules:")
print(f"    Arch A (K4D10G verbatim per-vec):                       {arch_a}")
print(f"    Arch B (shared PtR/Up + 1 Ctx/vec + packed Parts):      {ptr_mods + up_mods + ctx_per_vec + part_packed_80 + job_mains}")
print(f"    Arch C (shared PtR/Up + packed 3 Ctx/mod + packed Parts): {ptr_mods + up_mods + math.ceil(ctx_per_vec/3) + part_packed_80 + job_mains}")
print(f"    Arch D (optimistic: packed Ctx+Part inside 1/job):      {ptr_mods + up_mods + sum(max(1, math.ceil(lv/80)) for lv in job_leaves.values()) + job_mains}")
