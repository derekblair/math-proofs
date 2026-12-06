import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, '/workspace/research/STRC6')
import cegar_d4 as cg
from pysat.solvers import Solver

# 1. Inspect (15, 9) and (15, 7) D=6 T=20 models with corrected cpairs clique decoding
def decode_fixed(n, r0, model):
    pos = {l for l in model if l > 0}
    adj = [set() for _ in range(n)]
    edges = []
    clique = []
    cp_set = set(cg.cpairs(n, r0))
    for u in range(n):
        for v in range(u + 1, n):
            if cg.e_var(n, u, v) in pos:
                adj[u].add(v); adj[v].add(u)
                edges.append((u, v))
            if (u, v) in cp_set and cg.c_var(n, u, v) in pos:
                clique.append((u, v))
    return [sorted(s) for s in adj], edges, clique

for r0 in (7, 9):
    base, nv = cg.cnf_gen(15, r0, 6, 20)
    with Solver(name="cadical195", bootstrap_with=base) as s:
        while True:
            assert s.solve()
            adj, edges, cl = decode_fixed(15, r0, s.get_model())
            cy = cg.find_c6_cycles(adj, 15, limit=50)
            if not cy:
                degs = sorted(len(a) for a in adj)
                min_nbhd = min(len(set(adj[u]) | set(adj[v]) | {u, v}) for u, v in cl)
                print(f"(15,{r0}) T=20 model: |E|={len(edges)}, |C|={len(cl)}, degs={degs}, min_r0(C)={min_nbhd}")
                break
            for c in cy: s.add_clause(cg.c6_clause(15, c))

# 2. Test (16, 8) D=6 T=21 WITH lightBaseCNF + upfront T1 + T2b + T2a on 2 representative profiles (timeout 10s each)
def gen_light_with_anchor(n, r0, D, T, k11, k10, k01, use_t2a=False):
    cl, top_m1 = cg.cnf_gen(n, r0, D, T)
    top = top_m1 + 1
    # profile unit clauses
    for i in range(k11):
        cl.append([cg.e_var(n, 0, 2+i)]); cl.append([cg.e_var(n, 1, 2+i)])
    for i in range(k10):
        cl.append([cg.e_var(n, 0, 2+k11+i)]); cl.append([-cg.e_var(n, 1, 2+k11+i)])
    for i in range(k01):
        cl.append([-cg.e_var(n, 0, 2+k11+k10+i)]); cl.append([cg.e_var(n, 1, 2+k11+k10+i)])
    dmin = max(1, r0 - D)
    for u in range(n):
        c, top = cg.at_least_seq(cg.deg_lits(n, r0, u), dmin, top)
        cl.extend(c)
    s11 = list(range(2, 2+k11))
    s10 = list(range(2+k11, 2+k11+k10))
    s01 = list(range(2+k11+k10, r0))
    n0 = s11 + s10; n1 = s11 + s01
    sVerts = list(range(2, r0))
    oVerts = list(range(r0, n))
    soVerts = list(range(2, n))
    # T1
    for a0 in n0:
        for a1 in n1:
            if a0 == a1: continue
            for u in soVerts:
                if u == a0 or u == a1: continue
                for v in soVerts:
                    if v == a0 or v == a1 or v == u: continue
                    cl.append(cg.c6_clause(n, (0, a0, u, v, a1, 1)))
    if use_t2a:
        for z, nz in ((0, n0), (1, n1)):
            for i in range(len(nz)):
                for j in range(i+1, len(nz)):
                    a, b = nz[i], nz[j]
                    for o1 in oVerts:
                        for o2 in oVerts:
                            if o2 == o1: continue
                            for o3 in oVerts:
                                if o3 == o1 or o3 == o2: continue
                                cl.append(cg.c6_clause(n, (z, a, o1, o2, o3, b)))
    # T2b
    for z, nz in ((0, n0), (1, n1)):
        for i in range(len(nz)):
            for j in range(i+1, len(nz)):
                a, b = nz[i], nz[j]
                rem = [s for s in sVerts if s != a and s != b]
                for s1 in rem:
                    for s2 in rem:
                        if s2 == s1: continue
                        for s3 in rem:
                            if s3 == s1 or s3 == s2: continue
                            cl.append(cg.c6_clause(n, (z, a, s1, s2, s3, b)))
    return cl, top - 1

for prof in [(0, 5, 1), (0, 3, 3), (2, 2, 2)]:
    t0 = time.time()
    cl, nv = gen_light_with_anchor(16, 8, 6, 21, *prof, use_t2a=True)
    cuts = 0; it = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while True:
            it += 1
            if not s.solve():
                st = "UNSAT"; break
            adj, _, _ = decode_fixed(16, 8, s.get_model())
            cy = cg.find_c6_cycles(adj, 16, limit=50)
            if not cy:
                st = "SAT"; break
            for c in cy:
                s.add_clause(cg.c6_clause(16, c)); cuts += 1
            if time.time() - t0 > 15:
                st = "TIMEOUT15"; break
    print(f"(16,8){prof} light+T1+T2a+T2b: nv={nv} cl={len(cl)} st={st} iters={it} cuts={cuts} s={round(time.time()-t0,2)}")
