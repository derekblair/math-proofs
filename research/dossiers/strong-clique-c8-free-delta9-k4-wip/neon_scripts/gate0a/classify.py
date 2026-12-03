# Neon gate-0A work, not a proof; native review pending
"""Classify the 141 open (7,0) orbits at Delta = 9 (and verify g>=1 dominance over g=0)."""

import json
import itertools
import collections
import networkx as nx

with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

print(f"Total orbits: {len(orbits)}")
by_g = collections.Counter(o["g"] for o in orbits)
print("By g:", dict(by_g))

g0 = [o for o in orbits if o["g"] == 0]
gpos = [o for o in orbits if o["g"] > 0]

# Verify dominance of g>=1 over g=0 up to Aut(G[U])
g0_by_F = collections.defaultdict(list)
for idx, o in enumerate(g0):
    g0_by_F[o["F_id"]].append((idx, o))

dom_ok = 0
dom_fail = []
for o in gpos:
    F_id = o["F_id"]
    G = nx.Graph()
    G.add_nodes_from(range(7))
    G.add_edges_from(o["GU_edges"])
    auts = list(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    found = False
    for idx0, o0 in g0_by_F[F_id]:
        for p in auts:
            if all(o["m"][p[i]] >= o0["m"][i] for i in range(7)):
                found = True
                break
        if found:
            break
    if found:
        dom_ok += 1
    else:
        dom_fail.append(o)

print(f"g>=1 dominance check: {dom_ok}/{len(gpos)} dominate an open g=0 orbit (failures: {len(dom_fail)})")

# Inspect all 50 F-classes in g=0
by_F = collections.defaultdict(list)
for idx, o in enumerate(g0):
    by_F[o["F_id"]].append((idx, o))

print(f"\nDistinct F_ids in g=0: {len(by_F)}")

def describe_GU(edges):
    G = nx.Graph()
    G.add_nodes_from(range(7))
    G.add_edges_from(edges)
    comps = sorted([G.subgraph(c) for c in nx.connected_components(G)],
                   key=lambda H: (-H.number_of_nodes(), -H.number_of_edges()))
    cliques = list(nx.find_cliques(G))
    omega = max(len(c) for c in cliques)
    parts = []
    for H in comps:
        n, e = H.number_of_nodes(), H.number_of_edges()
        if n == 1:
            parts.append("K1")
        elif n == 2:
            parts.append("K2")
        elif e == n * (n - 1) // 2:
            parts.append(f"K{n}")
        elif e == n * (n - 1) // 2 - 1:
            parts.append(f"K{n}-e")
        else:
            ds = "".join(str(d) for d in sorted((d for _, d in H.degree()), reverse=True))
            parts.append(f"G({n}v,{e}e,d={ds})")
    return "+".join(parts), omega, sorted((d for _, d in G.degree()), reverse=True)

# Check existing simple rules on g0:
# 1) Generalized class 5 (v0 non-adj to a,b,c; a-b-c path in G[U])
def check_class5_gen(o):
    GU = {tuple(sorted(e)) for e in o["GU_edges"]}
    m, cap = o["m"], o["cap"]
    for v0 in range(7):
        for b in range(7):
            if b == v0 or tuple(sorted((v0, b))) in GU: continue
            Rb = max(0, min(m[v0], m[b]) - 2)
            nbrs = [x for x in range(7) if x not in (v0, b) and tuple(sorted((b, x))) in GU and tuple(sorted((v0, x))) not in GU]
            for a, c in itertools.combinations(nbrs, 2):
                Ra = max(0, min(m[v0], m[a]) - 2)
                Rc = max(0, min(m[v0], m[c]) - 2)
                i1 = Ra + Rb - cap[v0]
                i2 = Rb + Rc - cap[v0]
                if min(i1, i2) >= 1 and max(i1, i2) >= 2 and min(Ra, Rc) >= 3 and max(Ra, Rc) >= 4:
                    return True
    return False

# 2) Generalized class 1: U has a-b edge, {a,b} complete to {x1,x2,x3} (or at least a~x1,x2,x3, b~x1,x2,x3),
#    u5-u6 edge in G[U], u5,u6 non-adj to {x1,x2,x3}, x1 non-adj x2, m[x1],m[x2],m[x3] >= 4 (wait: need c(x1,x2)>=1 and X[x1]>=3, X[x3]>=4? Let's check exact bounds!)
#    Wait: in class1 (beta):
#    need: nonE(5, x) and nonE(6, y) => min(m[5], m[x]) >= 3 and min(m[6], m[y]) >= 3
#    need: w2 in X[5] - {z} => m[5] >= 2 (already >= 3)
#    need: c in CN(x1, x2) => min(m[x1], m[x2]) >= 3 (if x1 !~ x2)
#    need: a in X[x1] - {z, c} => m[x1] >= 3
#    need: b in X[x3] - {z, a, c} => m[x3] >= 4
#    AND in (alpha): 5 - w - x - 0 - 1 - y - d - 6 - 5 needs x != y, 0-1 in GU, x~0, y~1 (or x~1, y~0)!
#    AND in (beta): w2 - a - x1 - c - x2 - 0 - x3 - b - w2 needs x2~0, x3~0!
def check_class1_gen(o):
    GU = {tuple(sorted(e)) for e in o["GU_edges"]}
    adj = lambda u, v: u != v and tuple(sorted((u, v))) in GU
    m = o["m"]
    for u5, u6 in GU:
        if m[u5] < 3 or m[u6] < 3: continue
        # Find pairs (u0, u1) with u0~u1, distinct from u5, u6
        rem = [v for v in range(7) if v not in (u5, u6)]
        for u0, u1 in itertools.permutations(rem, 2):
            if not adj(u0, u1): continue
            xs = [v for v in rem if v not in (u0, u1)]
            # xs has 3 vertices; need all non-adj to u5, u6, all adj to u0, u1 (wait: let's check minimal adj needed)
            if any(adj(u5, x) or adj(u6, x) for x in xs): continue
            if not all(adj(u0, x) and adj(u1, x) for x in xs): continue
            if any(m[x] < 3 for x in xs): continue
            # need some non-edge x1 !~ x2 in xs, with x3 having m[x3] >= 4
            for x1, x2, x3 in itertools.permutations(xs):
                if not adj(x1, x2) and m[x1] >= 3 and m[x2] >= 3 and m[x3] >= 4:
                    return True
    return False

c5_hits = sum(1 for o in g0 if check_class5_gen(o))
c1_hits = sum(1 for o in g0 if check_class1_gen(o))
print(f"Immediate hits on g=0 (114): generalized class5 = {c5_hits}, generalized class1 = {c1_hits}")

print("\n--- Summary of all 50 F-classes in g=0 ---")
summary = []
for F_id, items in sorted(by_F.items(), key=lambda kv: (-kv[1][0][1]["eGU"], kv[0])):
    o0 = items[0][1]
    desc, omega, dseq = describe_GU(o0["GU_edges"])
    n_g1 = sum(1 for o in gpos if o["F_id"] == F_id and o["g"] == 1)
    n_g2 = sum(1 for o in gpos if o["F_id"] == F_id and o["g"] == 2)
    c1 = sum(1 for _, o in items if check_class1_gen(o))
    c5 = sum(1 for _, o in items if check_class5_gen(o))
    summary.append((F_id, o0["eGU"], omega, len(items), n_g1, n_g2, desc, o0["cap"], [o["m"] for _, o in items], c1, c5))
    ms_str = "; ".join(str(o["m"]) for _, o in items[:3]) + (f" (+{len(items)-3} more)" if len(items) > 3 else "")
    print(f"F={F_id:4d} eGU={o0['eGU']:2d} w={omega} #g0={len(items):2d} (g1={n_g1},g2={n_g2}) c1={c1} c5={c5} | {desc:35s} | cap={o0['cap']} | m={ms_str}")

print("\nBy clique number omega(G[U]):")
w_cnt = collections.Counter()
w_F = collections.Counter()
for F_id, eGU, omega, ng0, ng1, ng2, desc, cap, ms, c1, c5 in summary:
    w_cnt[omega] += ng0
    w_F[omega] += 1
for w in sorted(w_cnt, reverse=True):
    print(f"  omega={w}: {w_cnt[w]} orbits across {w_F[w]} F-classes")

print("\nBy eGU:")
e_cnt = collections.Counter(o["eGU"] for o in g0)
for e in sorted(e_cnt, reverse=True):
    print(f"  eGU={e:2d}: {e_cnt[e]} orbits")

print("\nSlack (sum(cap) - need) distribution in g=0:")
sl_cnt = collections.Counter(sum(o["cap"]) - o["need"] for o in g0)
for s in sorted(sl_cnt):
    print(f"  total slack={s}: {sl_cnt[s]} orbits")
