import sys, itertools
sys.dont_write_bytecode = True

# Check n=9, d=6, |R|=2 (R={r1, r2}), F[N] = any P5-free tree T_6 (5 edges on N={0..5}):
# Can e(N, R) >= 7 (with r1~r2 allowed!) avoid C6 AND ExtR3 (no 5-set with >=8 edges, or 7-edge [2,2,3,3,4]/[2,3,3,3,3])?
trees6 = [
    ("K_{1,5}", [(0,1),(0,2),(0,3),(0,4),(0,5)]),
    ("DS(4,2)", [(0,1),(0,2),(0,3),(0,4),(4,5)]),  # 4-star + 1 leaf -> has P4 1-0-4-5, no P5!
    ("DS(3,3)", [(0,1),(0,2),(0,3),(3,4),(3,5)]),  # 2 leaves on 0, 2 leaves on 3 -> no P5!
]

def has_c6_full(n, adj):
    al = [sorted(a) for a in adj]
    for v0 in range(n):
        for v1 in al[v0]:
            if v1 <= v0: continue
            for v2 in al[v1]:
                if v2 <= v0 or v2 == v1: continue
                for v3 in al[v2]:
                    if v3 <= v0 or v3 == v1 or v3 == v2: continue
                    for v4 in al[v3]:
                        if v4 <= v0 or v4 == v1 or v4 == v2 or v4 == v3: continue
                        for v5 in al[v4]:
                            if v5 <= v1 or v5 == v2 or v5 == v3 or v5 == v4: continue
                            if v0 in adj[v5]: return True
    return False

def has_ext_r3(n, adj):
    for sub in itertools.combinations(range(n), 5):
        m = sum(1 for a, b in itertools.combinations(sub, 2) if b in adj[a])
        if m >= 8: return True
        if m == 7:
            degs = sorted(sum(1 for b in sub if b in adj[a]) for a in sub)
            if degs not in ([2,2,2,4,4], [1,3,3,3,4]): return True
    return False

for name, tes in trees6:
    best_e = 0; best_ext = 0
    for m1 in range(64):
        for m2 in range(m1, 64):
            e_nr = bin(m1).count("1") + bin(m2).count("1")
            if e_nr < 7: continue
            for r12 in (0, 1):
                # total edges = 6 + 5 + e_nr + r12 >= 19?
                if 11 + e_nr + r12 < 19: continue
                # build graph on 9 verts: 0..5=N, 6=v, 7=r1, 8=r2
                adj = [set() for _ in range(9)]
                for a, b in tes: adj[a].add(b); adj[b].add(a)
                for a in range(6): adj[6].add(a); adj[a].add(6)
                for a in range(6):
                    if (m1 >> a) & 1: adj[7].add(a); adj[a].add(7)
                    if (m2 >> a) & 1: adj[8].add(a); adj[a].add(8)
                if r12: adj[7].add(8); adj[8].add(7)
                # max deg <= 6 check!
                if any(len(a) > 6 for a in adj): continue
                if has_c6_full(9, adj): continue
                best_e = max(best_e, 11 + e_nr + r12)
                if not has_ext_r3(9, adj):
                    best_ext = max(best_ext, 11 + e_nr + r12)
                    print(f"  SURVIVOR {name}: m1={bin(m1)} m2={bin(m2)} r12={r12} |E|={11+e_nr+r12}")
    print(f"Tree {name}: max |E| >=19 (C6-free)={best_e}, (C6+ExtR3-free)={best_ext}")
