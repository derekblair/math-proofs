# Neon gate-0B work, not a proof; native review pending
"""Gate 0B end-to-end, list-free, sound certificate generator & kernel-style verifier
for cells (2,5) and (1,6) at k = 4, Delta = 9 (and reusable for Delta = 10 calibration).

Architecture:
  - GENERATOR: constructs explicit per-leaf certificates (no geng/genc8d7/SAT):
      Stage 0: SCCyc(9..15) branching certificates with explicit C8 witnesses.
      Stage 1: NO-QH 9v e>=emin 2-level individualisation tree (K4D10Z.Chk + .dense7).
      Stage 2: 9v canonicalisation (explicit .iso permutations) + hereditary SC-cut + (2,5)[4,1] check.
      Stage 3: 9v -> 10v degree-<=3 attachment (incl. d=0) with explicit .c8/.dense7/.iso certs
               + 10v hereditary SC-cut + (2,5)[5] 10v e>=25 closure.
      Stage 4: 10v -> 11v degree-<=3 attachment (incl. d=0) with explicit .deg_gt9/.c8/.dense7/.iso certs
               + 11v e>=27 SC-cut closure (proving U_sc(11) <= 26, NO QH!)
               + 11v e in {25,26} closure via SC-cut, (2,5)-QH, Deg9SatEdge (and Hub' on idx 0, 1).
  - VERIFIER (verify_*): completely independent pure-Python mirror of Lean `decide +kernel`
    evaluation. Uses ZERO graph search, ZERO networkx, ZERO SAT; checks every explicit witness.
"""

import itertools
import json
import math
import os
import pickle
import resource
import sys
import time
from collections import Counter, defaultdict
import networkx as nx


# ==============================================================================
# BIT-GRAPH UTILITIES (exact mirror of K4D10S.CS: bit 16*a + b, n <= 16)
# ==============================================================================

def adj_to_nat(adj):
    """Convert adjacency bitmask array adj[0..n-1] to K4D10S.CS Nat encoding (bit 16*a+b)."""
    n = len(adj)
    A = 0
    for a in range(n):
        m = adj[a]
        for b in range(n):
            if (m >> b) & 1:
                A |= 1 << (16 * a + b)
    return A

def nat_has(A, a, b):
    return ((A >> (16 * a + b)) & 1) != 0

def nat_add(A, a, b):
    return A | (1 << (16 * a + b)) | (1 << (16 * b + a))

def nat_to_adj(n, A):
    adj = [0] * n
    for a in range(n):
        row = (A >> (16 * a)) & ((1 << n) - 1)
        adj[a] = row
    return adj

def adj_edge_count(adj):
    return sum(m.bit_count() for m in adj) // 2

def adj_to_nx(adj):
    n = len(adj)
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for a in range(n):
        for b in range(a + 1, n):
            if (adj[a] >> b) & 1:
                G.add_edge(a, b)
    return G

def get_vmhwm_kib():
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


# ==============================================================================
# STAGE 0: SCCyc(9..15) EXPLICIT CERTIFICATE GENERATOR & KERNEL VERIFIER
# ==============================================================================

def sccyc_clauses(L):
    """All strong-clique 4-clauses between vertex-disjoint non-adjacent cycle edges of C_L."""
    cyc_set = {tuple(sorted((i, (i + 1) % L))) for i in range(L)}
    clauses = []
    for i in range(L):
        a, b = i, (i + 1) % L
        for j in range(i + 2, L):
            c, d = j, (j + 1) % L
            if len({a, b, c, d}) < 4:
                continue
            ps = [tuple(sorted((p, q))) for p in (a, b) for q in (c, d)]
            if any(p in cyc_set for p in ps):
                continue
            clauses.append(tuple(ps))
    return clauses

def find_p7_path(n, adj, u, v):
    """Find an explicit 8-vertex simple path [u, v, x2, ..., x7] where (v,x2),...,(x7,u) are edges in adj.
    Adding (u,v) closes the 8-cycle [u, v, x2, ..., x7]. Matches K4D10S.CS.witOK!"""
    # Need 7-edge path from v to u in adj (length 8 vertices)
    st = [(v, 1 << v, [v])]
    while st:
        x, mk, path = st.pop()
        if len(path) == 7:
            if (adj[x] >> u) & 1:
                return [u] + path
            continue
        rem = adj[x] & ~mk & ~(1 << u)
        while rem:
            lsb = rem & -rem
            y = lsb.bit_length() - 1
            rem ^= lsb
            st.append((y, mk | lsb, path + [y]))
    return None

def generate_sccyc_cert(L):
    """Generate explicit ChordSound-style branching certificate proving strong-clique C_L is impossible."""
    clauses = sccyc_clauses(L)
    cyc_set = {tuple(sorted((i, (i + 1) % L))) for i in range(L)}
    noncyc = [(u, v) for u in range(L) for v in range(u + 1, L) if (u, v) not in cyc_set]
    base_adj = [0] * L
    for u, v in cyc_set:
        base_adj[u] |= 1 << v
        base_adj[v] |= 1 << u

    stats = {"nodes": 0, "leaves": 0, "forbs": 0}

    def dfs(adj, forb_set):
        stats["nodes"] += 1
        # Collect forbids & units step by step as explicit tree wrappers
        prefix = []
        adj = list(adj)
        forb_set = set(forb_set)
        while True:
            changed = False
            # 1. C8 forbids
            for u, v in noncyc:
                if ((adj[u] >> v) & 1) or (u, v) in forb_set:
                    continue
                w = find_p7_path(L, adj, u, v)
                if w is not None:
                    forb_set.add((u, v))
                    prefix.append(("forb", w))
                    stats["forbs"] += 1
                    changed = True
            # 2. Check clauses
            for ci, cl in enumerate(clauses):
                sat = False
                open_ps = []
                for p in cl:
                    if (adj[p[0]] >> p[1]) & 1:
                        sat = True
                        break
                    if p not in forb_set:
                        open_ps.append(p)
                if sat:
                    continue
                if len(open_ps) == 0:
                    stats["leaves"] += 1
                    node = ("contra", ci)
                    for tag, data in reversed(prefix):
                        node = (tag, data, node)
                    return node
                if len(open_ps) == 1:
                    u, v = open_ps[0]
                    w = find_p7_path(L, adj, u, v)
                    if w is not None:
                        stats["forbs"] += 1
                        stats["leaves"] += 1
                        node = ("forb", w, ("contra", ci))
                        for tag, data in reversed(prefix):
                            node = (tag, data, node)
                        return node
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                    prefix.append(("unit", (ci, u, v)))
                    changed = True
                    break
            if not changed:
                break

        # Pick smallest unsatisfied clause
        best_ci = None
        best_open = None
        for ci, cl in enumerate(clauses):
            sat = False
            open_ps = []
            for p in cl:
                if (adj[p[0]] >> p[1]) & 1:
                    sat = True
                    break
                if p not in forb_set:
                    open_ps.append(p)
            if sat:
                continue
            if best_open is None or len(open_ps) < len(best_open):
                best_ci = ci
                best_open = open_ps
                if len(best_open) == 2:
                    break
        assert best_open is not None, f"SCCyc({L}) unexpectedly SAT!"
        branches = []
        f_cur = set(forb_set)
        for u, v in best_open:
            adj2 = list(adj)
            adj2[u] |= 1 << v
            adj2[v] |= 1 << u
            child = dfs(adj2, f_cur)
            branches.append((u, v, child))
            f_cur.add((u, v))
        node = ("branch", best_ci, branches)
        for tag, data in reversed(prefix):
            node = (tag, data, node)
        return node

    tree = dfs(base_adj, set())
    return tree, stats

def verify_wit_c8(n, A, c):
    """Exact mirror of K4D10S.CS.witOK: c is 8 distinct vertices < n, c[1]-c[2]-...-c[7]-c[0] in A."""
    if len(c) != 8 or len(set(c)) != 8 or not all(0 <= x < n for x in c):
        return False
    for i in range(7):
        if not nat_has(A, c[i + 1], c[(i + 2) % 8]):
            return False
    return True

def verify_full_c8(n, A, c):
    """Exact mirror of C8 witness: 8 distinct vertices < n with all 8 cyclic edges in A."""
    if len(c) != 8 or len(set(c)) != 8 or not all(0 <= x < n for x in c):
        return False
    for i in range(8):
        if not nat_has(A, c[i], c[(i + 1) % 8]):
            return False
    return True

def verify_sccyc_cert(L, tree):
    """Pure kernel-style verifier for SCCyc(L) certificate."""
    clauses = sccyc_clauses(L)
    A0 = 0
    for i in range(L):
        A0 = nat_add(A0, i, (i + 1) % L)

    def chk(node, A, F):
        tag = node[0]
        if tag == "forb":
            _, c, child = node
            if not verify_wit_c8(L, A, c):
                return False
            return chk(child, A, nat_add(F, c[0], c[1]))
        if tag == "unit":
            _, (ci, u, v), child = node
            if not (0 <= ci < len(clauses)):
                return False
            cl = clauses[ci]
            p = (min(u, v), max(u, v))
            if p not in cl:
                return False
            # All OTHER pairs in cl must be in F!
            for q in cl:
                if q != p and not nat_has(F, q[0], q[1]):
                    return False
            return chk(child, nat_add(A, u, v), F)
        if tag == "contra":
            _, ci = node
            if not (0 <= ci < len(clauses)):
                return False
            return all(nat_has(F, q[0], q[1]) for q in clauses[ci])
        if tag == "branch":
            _, ci, branches = node
            if not (0 <= ci < len(clauses)):
                return False
            cl = clauses[ci]
            # Every pair in cl not in F must appear in branches (in order),
            # and earlier branch pairs are added to F for subsequent branches!
            F_cur = F
            covered = set()
            for u, v, child in branches:
                p = (min(u, v), max(u, v))
                if p not in cl:
                    return False
                if not chk(child, nat_add(A, u, v), F_cur):
                    return False
                covered.add(p)
                F_cur = nat_add(F_cur, u, v)
            # Every pair in cl must either already be in F or have been branched on!
            for q in cl:
                if q not in covered and not nat_has(F, q[0], q[1]):
                    return False
            return True
        return False

    return chk(tree, A0, 0)


# ==============================================================================
# SHARED EXPLICIT WITNESS GENERATORS & KERNEL VERIFIERS
# ==============================================================================

SUB7_CACHE = {}
def get_sub7(n):
    if n not in SUB7_CACHE:
        SUB7_CACHE[n] = list(itertools.combinations(range(n), 7))
    return SUB7_CACHE[n]

def find_dense7(n, adj):
    """Return a 7-tuple S7 with >= 18 induced edges in adj, or None."""
    if adj_edge_count(adj) < 18:
        return None
    for comb in get_sub7(n):
        vm = 0
        for v in comb:
            vm |= 1 << v
        ec = sum((adj[v] & vm).bit_count() for v in comb) // 2
        if ec >= 18:
            return list(comb)
    return None

def verify_dense7(n, A, S7):
    """Pure kernel check: S7 has 7 distinct vertices < n spanning >= 18 edges in A."""
    if len(S7) != 7 or len(set(S7)) != 7 or not all(0 <= x < n for x in S7):
        return False
    ec = 0
    for i in range(7):
        for j in range(i + 1, 7):
            if nat_has(A, S7[i], S7[j]):
                ec += 1
    return ec >= 18

def find_c8_in_graph(n, adj):
    """Find an explicit 8-cycle [v0..v7] in adj, or None."""
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                w = find_p7_path(n, adj, u, v)
                if w is not None:
                    return w
    return None

def find_c8_containing_vertex(n, adj, new_v):
    """Fast check for a C8 passing through new_v (when adj - new_v is already C8-free!)."""
    nb = adj[new_v]
    nbrs = [u for u in range(n) if (nb >> u) & 1]
    if len(nbrs) < 2:
        return None
    # Need a 7-vertex path between two distinct neighbors u, w of new_v avoiding new_v!
    for i in range(len(nbrs)):
        u = nbrs[i]
        targets = 0
        for j in range(i + 1, len(nbrs)):
            targets |= 1 << nbrs[j]
        st = [(u, (1 << new_v) | (1 << u), [u])]
        while st:
            x, mk, path = st.pop()
            if len(path) == 7:
                if (targets >> x) & 1:
                    return [new_v] + path
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                st.append((y, mk | lsb, path + [y]))
    return None

def verify_iso(n, A_src, A_dst, perm):
    """Pure kernel check: perm is a bijection on 0..n-1 with A_src(i,j) == A_dst(perm[i], perm[j])."""
    if len(perm) != n or len(set(perm)) != n or not all(0 <= x < n for x in perm):
        return False
    for i in range(n):
        pi = perm[i]
        for j in range(i + 1, n):
            if nat_has(A_src, i, j) != nat_has(A_dst, pi, perm[j]):
                return False
    return True

def _sub_path_witnesses(adj, verts, max_k=6):
    """Compute one explicit simple path witness inside verts for each (u, v, k) with k in 2..max_k."""
    vm = 0
    for v in verts:
        vm |= 1 << v
    # Map pair (u, v) (u < v) -> dict {k: path_list}
    wits = {}
    for i, u in enumerate(verts):
        for v in verts[i + 1:]:
            wits[(u, v)] = {}
    for s in verts:
        st = [(s, 1 << s, [s])]
        while st:
            x, mk, path = st.pop()
            k = len(path)
            if k >= 2 and s < x:
                d = wits[(s, x)]
                if k not in d:
                    d[k] = path
            if k == max_k:
                continue
            rem = adj[x] & vm & ~mk
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                st.append((y, mk | lsb, path + [y]))
    return wits

def _find_tau_ge2_wits(adj, verts):
    """Return {v: (x, y)} witnessing tau(adj[verts]) >= 2 (and no isolated vertices), or None."""
    vm = 0
    for v in verts:
        vm |= 1 << v
    edges = []
    for i, u in enumerate(verts):
        if (adj[u] & vm) == 0:
            return None  # isolated vertex
        for v in verts[i + 1:]:
            if (adj[u] >> v) & 1:
                edges.append((u, v))
    if not edges:
        return None
    wits = {}
    for v in verts:
        found = None
        for x, y in edges:
            if x != v and y != v:
                found = (x, y)
                break
        if found is None:
            return None
        wits[v] = found
    return wits

def _try_sc_cut_pair(adj, A_raw, B_raw):
    """Try to construct a compact explicit SC-cut certificate on disjoint A_raw, B_raw."""
    def non_iso(vs):
        vm = 0
        for v in vs:
            vm |= 1 << v
        return sorted(v for v in vs if (adj[v] & vm) != 0)
    A_v = non_iso(A_raw)
    B_v = non_iso(B_raw)
    if len(A_v) < 3 or len(B_v) < 3:
        return None
    tauA = _find_tau_ge2_wits(adj, A_v)
    if tauA is None:
        return None
    tauB = _find_tau_ge2_wits(adj, B_v)
    if tauB is None:
        return None
    wA = _sub_path_witnesses(adj, A_v, max_k=6)
    wB = _sub_path_witnesses(adj, B_v, max_k=6)
    # Check universal complementary path lengths jA + jB = 8, and retain ONLY needed lengths!
    usedA = defaultdict(set)
    usedB = defaultdict(set)
    for pa, dA in wA.items():
        for pb, dB in wB.items():
            # Prefer k=4 (P4+P4) if available for compactness
            chosen = None
            for k in (4, 3, 5, 2, 6):
                if k in dA and (8 - k) in dB:
                    chosen = k
                    break
            if chosen is None:
                return None
            usedA[pa].add(chosen)
            usedB[pb].add(8 - chosen)
    # Compact witness lists (only paths actually used!)
    pA_list = [wA[pa][k] for pa in sorted(usedA) for k in sorted(usedA[pa])]
    pB_list = [wB[pb][k] for pb in sorted(usedB) for k in sorted(usedB[pb])]
    return {
        "A": A_v,
        "B": B_v,
        "tauA": [(v, tauA[v][0], tauA[v][1]) for v in A_v],
        "tauB": [(v, tauB[v][0], tauB[v][1]) for v in B_v],
        "pathsA": pA_list,
        "pathsB": pB_list,
    }

def generate_sc_cut_cert(n, adj):
    """Find an explicit SC-cut certificate for graph adj (disconnected, cut-vertex, or 2-core cut)."""
    G = adj_to_nx(adj)
    # 1. Disconnected splits
    comps = sorted(nx.connected_components(G), key=len, reverse=True)
    if len(comps) >= 2:
        for i in range(len(comps)):
            A = sorted(comps[i])
            B = sorted(v for j, c in enumerate(comps) if j != i for v in c)
            cert = _try_sc_cut_pair(adj, A, B)
            if cert is not None:
                return cert
    # 2. Cut-vertex splits (direct + 2-core)
    def two_core_verts(vs):
        vs = set(vs)
        while True:
            rem = [v for v in vs if sum(1 for u in vs if (adj[v] >> u) & 1) < 2]
            if not rem:
                break
            for v in rem:
                vs.remove(v)
        return sorted(vs)

    for s in nx.articulation_points(G):
        H = G.copy()
        H.remove_node(s)
        cs = sorted(nx.connected_components(H), key=len, reverse=True)
        if len(cs) < 2:
            continue
        A = sorted(cs[0])
        B = sorted(v for c in cs[1:] for v in c)
        cert = _try_sc_cut_pair(adj, A, B)
        if cert is not None:
            return cert
        A2 = two_core_verts(A)
        B2 = two_core_verts(B)
        if A2 and B2:
            cert = _try_sc_cut_pair(adj, A2, B2)
            if cert is not None:
                return cert
        if A2:
            cert = _try_sc_cut_pair(adj, A2, B)
            if cert is not None:
                return cert
        if B2:
            cert = _try_sc_cut_pair(adj, A, B2)
            if cert is not None:
                return cert
    return None

def verify_sc_cut_cert(n, A_nat, cert):
    """Pure kernel-style verifier for SC-cut certificate."""
    Av = cert["A"]
    Bv = cert["B"]
    if not Av or not Bv:
        return False
    if len(set(Av)) != len(Av) or len(set(Bv)) != len(Bv):
        return False
    As = set(Av); Bs = set(Bv)
    if As & Bs:
        return False
    if not all(0 <= v < n for v in Av) or not all(0 <= v < n for v in Bv):
        return False
    # Check no isolated vertices + tau >= 2 via explicit witness edges
    for side, vs, sset, twits in [("A", Av, As, cert["tauA"]), ("B", Bv, Bs, cert["tauB"])]:
        if len(twits) != len(vs):
            return False
        seen = set()
        for v, x, y in twits:
            if v not in sset or x not in sset or y not in sset:
                return False
            if x == v or y == v or x == y or not nat_has(A_nat, x, y):
                return False
            seen.add(v)
        if seen != sset:
            return False
        # Also verify every vertex in vs has >= 1 incident edge in H[vs]
        for v in vs:
            if not any(u != v and nat_has(A_nat, v, u) for u in vs):
                return False
    # Build path-length bitmasks from explicit path witnesses ONLY
    def build_masks(vs, sset, plist):
        pm = {}
        for i, u in enumerate(vs):
            for v in vs[i + 1:]:
                pm[(u, v)] = 0
        for p in plist:
            k = len(p)
            if not (2 <= k <= 6) or len(set(p)) != k:
                return None
            if not all(v in sset for v in p):
                return None
            for i in range(k - 1):
                if not nat_has(A_nat, p[i], p[i + 1]):
                    return None
            a, b = p[0], p[-1]
            key = (a, b) if a < b else (b, a)
            pm[key] |= 1 << k
        return pm

    pmA = build_masks(Av, As, cert["pathsA"])
    pmB = build_masks(Bv, Bs, cert["pathsB"])
    if pmA is None or pmB is None:
        return False
    for ma in pmA.values():
        needB = 0
        for k in range(2, 7):
            if (ma >> k) & 1:
                needB |= 1 << (8 - k)
        for mb in pmB.values():
            if (mb & needB) == 0:
                return False
    return True


# ==============================================================================
# QH(2,5), Deg9SatEdge, AND Hub' CERTIFICATE GENERATORS & KERNEL VERIFIERS
# ==============================================================================

def _find_pk_witnesses(n, adj, k):
    """Return list of explicit k-vertex simple path witnesses (one per unordered endpoint pair) + R mask array."""
    seen = {}
    for s in range(n):
        st = [(s, 1 << s, [s])]
        while st:
            x, mk, path = st.pop()
            if len(path) == k:
                if s < x and (s, x) not in seen:
                    seen[(s, x)] = path
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                st.append((y, mk | lsb, path + [y]))
    wits = [seen[pair] for pair in sorted(seen)]
    R = [0] * n
    for p in wits:
        a, b = p[0], p[-1]
        R[a] |= 1 << b
        R[b] |= 1 << a
    return R, wits

def _nd_check(n, A_nat, R7, R6):
    """Exact mirror of K4D10Z.Sound.nd (fin := fun _ _ => false) on n vertices."""
    def indOK(v, R):
        for w in range(v):
            if ((R >> w) & 1) and nat_has(A_nat, v, w):
                return False
        return True

    def rec(v, S, T, R):
        if v == n:
            return False  # found an admissible pair!
        r7v = R7[v]; r6v = R6[v]
        bit = 1 << v
        if indOK(v, R):
            if not rec(v + 1, S, T, R | bit):
                return False
        if (r7v & S) == 0 and (r6v & T) == 0:
            if not rec(v + 1, S | bit, T, R):
                return False
        if (r7v & T) == 0 and (r6v & S) == 0:
            if not rec(v + 1, S, T | bit, R):
                return False
        if (r7v & S) == 0 and (r6v & T) == 0 and (r7v & T) == 0 and (r6v & S) == 0:
            if not rec(v + 1, S | bit, T | bit, R):
                return False
        return True

    return rec(0, 0, 0, 0)

def _abound_dfs(n, R7, allowed_mask, a):
    """Pure kernel-style DFS verifying every R7-free subset of allowed_mask has cardinality <= a."""
    verts = [v for v in range(n) if (allowed_mask >> v) & 1]
    m = len(verts)
    def rec(idx, cur_cnt, blk):
        if cur_cnt > a:
            return False
        for j in range(idx, m):
            v = verts[j]
            if not ((blk >> v) & 1):
                if not rec(j + 1, cur_cnt + 1, blk | R7[v]):
                    return False
        return True
    return rec(0, 0, 0)

def generate_qh25_cert(n, adj, target=43):
    """Generate explicit K4D10Z-style QH(2,5) certificate if closed, else None."""
    e = adj_edge_count(adj)
    A_nat = adj_to_nat(adj)
    R7, w7 = _find_pk_witnesses(n, adj, 7)
    R6, w6 = _find_pk_witnesses(n, adj, 6)
    # Find minimum a such that abound(R7, a) holds
    amax = 0
    def find_a(v, cur_cnt, blk):
        nonlocal amax
        if cur_cnt > amax:
            amax = cur_cnt
        for u in range(v, n):
            if not ((blk >> u) & 1):
                find_a(u + 1, cur_cnt + 1, blk | R7[u])
    find_a(0, 0, 0)
    # At Delta=9, target=43: e=25 => C_in=0 forced (if x0~x1 then n0,n1<=8 => |C|<=1+16+25=42),
    # so min_need = target - (0 if e <= 25 else 1) - e
    min_need = target - (0 if e <= 25 else 1) - e
    if 2 * amax >= min_need:
        return None
    if not _nd_check(n, A_nat, R7, R6):
        return None
    return {"R7": R7, "R6": R6, "w7": w7, "w6": w6, "a": amax, "e": e}

def verify_qh25_cert(n, A_nat, cert, target=43):
    """Pure kernel-style verifier for QH(2,5) certificate."""
    R7, R6, w7, w6, a = cert["R7"], cert["R6"], cert["w7"], cert["w6"], cert["a"]
    # Count edges directly from A_nat
    e = sum(1 for i in range(n) for j in range(i + 1, n) if nat_has(A_nat, i, j))
    if e != cert["e"]:
        return False
    # Verify w7 and w6 paths and rebuild masks
    for k, R, w in [(7, R7, w7), (6, R6, w6)]:
        built = [0] * n
        for p in w:
            if len(p) != k or len(set(p)) != k or not all(0 <= x < n for x in p):
                return False
            for i in range(k - 1):
                if not nat_has(A_nat, p[i], p[i + 1]):
                    return False
            built[p[0]] |= 1 << p[-1]
            built[p[-1]] |= 1 << p[0]
        if built != R:
            return False
        if any((R[v] >> v) & 1 for v in range(n)):
            return False
    min_need = target - (0 if e <= 25 else 1) - e
    if 2 * a >= min_need:
        return False
    if not _abound_dfs(n, R7, (1 << n) - 1, a):
        return False
    return _nd_check(n, A_nat, R7, R6)

def generate_deg9_sat_cert(n, adj, D=9, target=43):
    """Generate explicit Deg9SatEdge certificate if closed, else None."""
    e = adj_edge_count(adj)
    s9 = [v for v in range(n) if adj[v].bit_count() == D]
    sat_edge = None
    for i, u in enumerate(s9):
        for v in s9[i + 1:]:
            if (adj[u] >> v) & 1:
                sat_edge = (u, v)
                break
        if sat_edge is not None:
            break
    if sat_edge is None:
        return None
    min_need = target - (0 if e <= 25 else 1) - e
    rem_mask = ((1 << n) - 1) ^ sum(1 << v for v in s9)
    rem_cnt = rem_mask.bit_count()
    # Case A: |V \ S9| alone is already small enough! Zero P7 witnesses needed!
    if 2 * rem_cnt < min_need:
        return {"h0": sat_edge[0], "h1": sat_edge[1], "S9": s9, "w7": [], "a_sat": rem_cnt, "e": e}
    # Case B: Find minimal P7 witnesses between pairs in V \ S9
    R7_all, w7_all = _find_pk_witnesses(n, adj, 7)
    w7_rem = [p for p in w7_all if ((rem_mask >> p[0]) & 1) and ((rem_mask >> p[-1]) & 1)]
    # Try just 1 P7 witness first if rem_cnt - 1 already suffices!
    if 2 * (rem_cnt - 1) < min_need and w7_rem:
        return {"h0": sat_edge[0], "h1": sat_edge[1], "S9": s9, "w7": [w7_rem[0]], "a_sat": rem_cnt - 1, "e": e}
    R7 = [0] * n
    for p in w7_rem:
        R7[p[0]] |= 1 << p[-1]
        R7[p[-1]] |= 1 << p[0]
    a_sat = 0
    rem_verts = [v for v in range(n) if (rem_mask >> v) & 1]
    def find_a(idx, cur_cnt, blk):
        nonlocal a_sat
        if cur_cnt > a_sat:
            a_sat = cur_cnt
        for j in range(idx, len(rem_verts)):
            v = rem_verts[j]
            if not ((blk >> v) & 1):
                find_a(j + 1, cur_cnt + 1, blk | R7[v])
    find_a(0, 0, 0)
    if 2 * a_sat >= min_need:
        return None
    return {"h0": sat_edge[0], "h1": sat_edge[1], "S9": s9, "w7": w7_rem, "a_sat": a_sat, "e": e}

def verify_deg9_sat_cert(n, A_nat, cert, D=9, target=43):
    """Pure kernel-style verifier for Deg9SatEdge certificate."""
    h0, h1, s9, w7, a_sat = cert["h0"], cert["h1"], cert["S9"], cert["w7"], cert["a_sat"]
    if not (0 <= h0 < n and 0 <= h1 < n and h0 != h1):
        return False
    if not nat_has(A_nat, h0, h1):
        return False
    if len(set(s9)) != len(s9) or not all(0 <= v < n for v in s9):
        return False
    if h0 not in s9 or h1 not in s9:
        return False
    for v in s9:
        deg_v = sum(1 for u in range(n) if u != v and nat_has(A_nat, v, u))
        if deg_v != D:
            return False
    e = sum(1 for i in range(n) for j in range(i + 1, n) if nat_has(A_nat, i, j))
    if e != cert["e"]:
        return False
    min_need = target - (0 if e <= 25 else 1) - e
    if 2 * a_sat >= min_need:
        return False
    R7 = [0] * n
    for p in w7:
        if len(p) != 7 or len(set(p)) != 7 or not all(0 <= x < n for x in p):
            return False
        for i in range(6):
            if not nat_has(A_nat, p[i], p[i + 1]):
                return False
        R7[p[0]] |= 1 << p[-1]
        R7[p[-1]] |= 1 << p[0]
    if any((R7[v] >> v) & 1 for v in range(n)):
        return False
    rem_mask = ((1 << n) - 1) ^ sum(1 << v for v in s9)
    return _abound_dfs(n, R7, rem_mask, a_sat)

def check_hub_prime_25(n, adj, D=9):
    """Check K4D10Z-style Hub' closure for 11v e=25 (where n_x = 9 for both x in U):
    Exists hub h with deg_Q(h) >= 8 such that:
      - F1(h): every P7-free S missing h has |S| <= b_h < deg_Q(h) (so missing h forces >= 9-b_h W-nbrs all hitting h => deg(h) > 9),
      - F2(h): every admissible pair (S, T) has h in S u T."""
    A_nat = adj_to_nat(adj)
    R7, w7 = _find_pk_witnesses(n, adj, 7)
    R6, w6 = _find_pk_witnesses(n, adj, 6)
    for h in range(n):
        dh = adj[h].bit_count()
        if dh < 8:
            continue
        # Check F1(h): max P7-free missing h <= dh - 1
        miss_mask = ((1 << n) - 1) ^ (1 << h)
        if not _abound_dfs(n, R7, miss_mask, dh - 1):
            continue
        # Check F2(h): every admissible pair (S, T) has h in S u T (i.e. fin := h in S or h in T)
        def rec(v, S, T, R):
            if v == n:
                return (((S | T) >> h) & 1) != 0
            r7v = R7[v]; r6v = R6[v]; bit = 1 << v
            if all(not (((R >> w) & 1) and nat_has(A_nat, v, w)) for w in range(v)):
                if not rec(v + 1, S, T, R | bit):
                    return False
            if (r7v & S) == 0 and (r6v & T) == 0:
                if not rec(v + 1, S | bit, T, R):
                    return False
            if (r7v & T) == 0 and (r6v & S) == 0:
                if not rec(v + 1, S, T | bit, R):
                    return False
            if (r7v & S) == 0 and (r6v & T) == 0 and (r7v & T) == 0 and (r6v & S) == 0:
                if not rec(v + 1, S | bit, T | bit, R):
                    return False
            return True
        if rec(0, 0, 0, 0):
            return {"hub": h, "deg_h": dh, "b_h": dh - 1, "R7": R7, "R6": R6, "w7": w7, "w6": w6}
    return None


# ==============================================================================
# STAGE 1: NO-QH 9v e >= emin BASE TREE (EXACT K4D10Z.Chk + .dense7 SEMANTICS!)
# ==============================================================================

def root_ge_pp_pm_9(d0, k1, k2):
    """Exact mirror of K4D10Z/Root.lean (geOf, PpOf, PmOf) — transitively closed ge!"""
    def cellOf(i):
        if i == 0: return 0
        if i == 1: return 1
        if i <= 1 + k1: return 2
        if i <= d0: return 3
        if i <= d0 + k2: return 4
        return 5
    def inN1(b):
        return b <= 1 + k1 or (d0 < b <= d0 + k2)
    ge = []
    Pp = []
    Pm = []
    for i in range(9):
        for j in range(9):
            if (i == 0 and j >= 1) or (i < j and cellOf(i) == cellOf(j)) or (i == 1 and 2 <= j <= d0):
                ge.append((i, j))
            if (i == 0 and 1 <= j <= d0) or (i == 1 and 2 <= j < 9 and inN1(j)):
                Pp.append((i, j))
            if (i == 0 and d0 < j < 9) or (i == 1 and 2 <= j < 9 and not inN1(j)):
                Pm.append((i, j))
    return ge, Pp, Pm

def generate_9v_base_tree(emin=19, use_dense7=True, order_mode="lex"):
    """Build exact NO-QH 9v e>=emin certificate trees over all 120 root patterns (d0, k1, k2)
    matching K4D10Z.Chk (exact 1-pass transitively closed ge + optional up-closed .dense7 leaf)."""
    N = 9
    pairs = [(a, b) for a in range(N) for b in range(a + 1, N)] if order_mode == "lex" else \
            [(a, b) for b in range(1, N) for a in range(b)]
    P = len(pairs)
    pid = [[-1] * N for _ in range(N)]
    inc = [0] * N
    for i, (a, b) in enumerate(pairs):
        pid[a][b] = pid[b][a] = i
        inc[a] |= 1 << i
        inc[b] |= 1 << i
    full_p = (1 << P) - 1

    sub7_pmasks = []
    if use_dense7:
        for comb in itertools.combinations(range(N), 7):
            cs = set(comb)
            pm = 0
            for i, (a, b) in enumerate(pairs):
                if a in cs and b in cs:
                    pm |= 1 << i
            sub7_pmasks.append((list(comb), pm))

    stats = {"roots": 0, "nodes": 0, "leaves": 0, "deg": 0, "sum": 0, "dense7": 0, "surv": 0, "forbs": 0}
    root_trees = []
    labelled_survs = []  # list of (root_tuple, A_nat)
    tot_mods_gen9 = 0
    tot_weight = 0.0

    for d0 in range(1, 9):
        for k1 in range(0, d0):
            for k2 in range(0, 9 - d0):
                if 1 + k1 + k2 > d0:
                    continue
                stats["roots"] += 1
                ge, Pp, Pm = root_ge_pp_pm_9(d0, k1, k2)
                # Precompute predecessors in ge for fast 1-pass Dp
                preds = [[] for _ in range(N)]
                for u, v in ge:
                    preds[v].append(u)

                A0_p = 0; F0_p = 0
                for a, b in Pp:
                    A0_p |= 1 << pid[a][b]
                for a, b in Pm:
                    F0_p |= 1 << pid[a][b]

                def check_deg_sum(A_p, F_p):
                    cntA = [(A_p & inc[v]).bit_count() for v in range(N)]
                    Dn = [8 - (F_p & inc[v]).bit_count() for v in range(N)]
                    # Direct 1-pass check matching K4D10Z.Chk (.deg i j)
                    for i, j in ge:
                        if Dn[i] < cntA[j]:
                            return ("deg", i, j)
                    # Direct 1-pass Dp matching K4D10Z.Chk (.sum)
                    sd = 0
                    for j in range(N):
                        dp = Dn[j]
                        for i in preds[j]:
                            if Dn[i] < dp:
                                dp = Dn[i]
                        sd += dp
                    if sd < 2 * emin:
                        return ("sum",)
                    return None

                def dfs(A_p, F_p):
                    stats["nodes"] += 1
                    leaf = check_deg_sum(A_p, F_p)
                    if leaf is not None:
                        stats["leaves"] += 1
                        stats[leaf[0]] += 1
                        return leaf, 1.0, 1, None
                    if use_dense7 and A_p.bit_count() >= 18:
                        for comb, pm in sub7_pmasks:
                            if (A_p & pm).bit_count() >= 18:
                                stats["leaves"] += 1
                                stats["dense7"] += 1
                                return ("dense7", comb), 1.0, 1, None
                    adj = [0] * N
                    tmp = A_p
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]; adj[a] |= 1 << b; adj[b] |= 1 << a
                    undec = full_p ^ (A_p | F_p)
                    forbs = []
                    tmp = undec
                    while tmp:
                        lsb = tmp & -tmp; p = lsb.bit_length() - 1; tmp ^= lsb
                        a, b = pairs[p]
                        w = find_p7_path(N, adj, a, b)
                        if w is not None:
                            F_p |= lsb
                            forbs.append(w)
                    nforb = len(forbs)
                    stats["forbs"] += nforb
                    fw = 0.1 * nforb
                    if nforb:
                        leaf = check_deg_sum(A_p, F_p)
                        if leaf is not None:
                            stats["leaves"] += 1
                            stats[leaf[0]] += 1
                            node = leaf
                            for w in reversed(forbs):
                                node = ("forb", w, node)
                            return node, fw + 1.0, 1, None
                    undec = full_p ^ (A_p | F_p)
                    if undec == 0:
                        stats["leaves"] += 1
                        stats["surv"] += 1
                        A_nat = adj_to_nat(adj)
                        idx = len(labelled_survs)
                        labelled_survs.append(((d0, k1, k2), A_nat))
                        node = ("surv", idx)
                        for w in reversed(forbs):
                            node = ("forb", w, node)
                        return node, fw + 1.0, 1, None
                    lsb = undec & -undec
                    p = lsb.bit_length() - 1
                    a, b = pairs[p]
                    t1, w1, l1, c1 = dfs(A_p | lsb, F_p)
                    t2, w2, l2, c2 = dfs(A_p, F_p | lsb)
                    node = ("split", a, b, t1, t2)
                    for w in reversed(forbs):
                        node = ("forb", w, node)
                    return node, fw + w1 + w2, l1 + l2, (c1, c2, w1, l1, w2, l2)

                tree, w, l, split_info = dfs(A0_p, F0_p)
                tot_weight += w
                root_trees.append(((d0, k1, k2), tree))
                # Exact gen9lean.py (L=400, <=100 leaves) module count
                def count_cuts(ww, ll, nd, is_root=False):
                    if (not is_root) and ww <= 400.0 and ll <= 100:
                        return 1
                    if nd is None:
                        return 1
                    c1, c2, w1, l1, w2, l2 = nd
                    return count_cuts(w1, l1, c1, False) + count_cuts(w2, l2, c2, False)
                if w <= 400.0 and l <= 100:
                    tot_mods_gen9 += 1
                else:
                    nc = count_cuts(w, l, split_info, True)
                    tot_mods_gen9 += nc + (nc + 89) // 90

    return root_trees, labelled_survs, stats, tot_weight, tot_mods_gen9

def verify_9v_base_tree(root_trees, labelled_survs, emin=19):
    """Pure kernel-style verifier mirroring K4D10Z.Chk (+ .dense7) on ALL 120 root trees."""
    N = 9
    expected_roots = set()
    for d0 in range(1, 9):
        for k1 in range(0, d0):
            for k2 in range(0, 9 - d0):
                if 1 + k1 + k2 <= d0:
                    expected_roots.add((d0, k1, k2))
    seen_roots = set()
    leaves_checked = 0
    forbs_checked = 0

    for (d0, k1, k2), tree in root_trees:
        seen_roots.add((d0, k1, k2))
        ge, Pp, Pm = root_ge_pp_pm_9(d0, k1, k2)
        ge_set = set(ge)
        preds = [[] for _ in range(N)]
        for u, v in ge:
            preds[v].append(u)
        A0 = 0; F0 = 0
        for a, b in Pp:
            A0 = nat_add(A0, a, b)
        for a, b in Pm:
            F0 = nat_add(F0, a, b)

        # Iterative stack to avoid Python recursion limits
        st = [(tree, A0, F0)]
        while st:
            node, A, F = st.pop()
            tag = node[0]
            if tag == "forb":
                _, c, child = node
                if not verify_wit_c8(N, A, c):
                    return False, f"bad forb C8 at root {(d0,k1,k2)}: {c}"
                forbs_checked += 1
                st.append((child, A, nat_add(F, c[0], c[1])))
            elif tag == "split":
                _, a, b, t1, t2 = node
                if not (0 <= a < N and 0 <= b < N and a != b):
                    return False, f"bad split pair {(a,b)}"
                st.append((t2, A, nat_add(F, a, b)))
                st.append((t1, nat_add(A, a, b), F))
            elif tag == "deg":
                _, i, j = node
                if (i, j) not in ge_set:
                    return False, f"deg pair {(i,j)} not in ge"
                Dn_i = sum(1 for w in range(N) if w != i and not nat_has(F, i, w))
                cntA_j = sum(1 for w in range(N) if nat_has(A, j, w))
                if not (Dn_i < cntA_j):
                    return False, f"deg check failed: Dn[{i}]={Dn_i} >= cntA[{j}]={cntA_j}"
                leaves_checked += 1
            elif tag == "sum":
                Dn = [sum(1 for w in range(N) if w != v and not nat_has(F, v, w)) for v in range(N)]
                sd = sum(min([Dn[j]] + [Dn[i] for i in preds[j]]) for j in range(N))
                if not (sd < 2 * emin):
                    return False, f"sum check failed: {sd} >= {2*emin}"
                leaves_checked += 1
            elif tag == "dense7":
                _, S7 = node
                if not verify_dense7(N, A, S7):
                    return False, f"dense7 check failed: {S7}"
                leaves_checked += 1
            elif tag == "surv":
                _, idx = node
                if not (0 <= idx < len(labelled_survs)):
                    return False, f"bad surv idx {idx}"
                if labelled_survs[idx][1] != A:
                    return False, f"surv A mismatch at {idx}"
                # Verify full(A, F)
                for x in range(N):
                    if nat_has(A, x, x):
                        return False, "loop in surv"
                    for y in range(x + 1, N):
                        if not (nat_has(A, x, y) or nat_has(F, x, y)):
                            return False, f"undecided pair {(x,y)} at surv {idx}"
                leaves_checked += 1
            else:
                return False, f"unknown tag {tag}"

    if seen_roots != expected_roots:
        return False, f"missing roots: {expected_roots - seen_roots}"
    return True, {"roots": len(seen_roots), "leaves_verified": leaves_checked, "forbs_verified": forbs_checked}


# ==============================================================================
# CANONICALISATION & EXTENSION STEPS (9v -> 10v -> 11v)
# ==============================================================================

class IsoCanonBank:
    """Groups graphs by (e, sorted deg seq) and finds explicit isomorphism permutations to canonical reps."""
    def __init__(self, n):
        self.n = n
        self.reps_nat = []    # list of A_nat
        self.reps_adj = []    # list of adj arrays
        self.reps_nx = []     # list of nx.Graph
        self.by_sig = defaultdict(list)

    def register_or_match(self, adj):
        """Return (rep_idx, perm) where perm[i] maps vertex i of adj to vertex perm[i] of reps[rep_idx]."""
        n = self.n
        G = adj_to_nx(adj)
        sig = (G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
        for idx in self.by_sig[sig]:
            gm = nx.algorithms.isomorphism.GraphMatcher(G, self.reps_nx[idx])
            if gm.is_isomorphic():
                mp = gm.mapping
                perm = [mp[i] for i in range(n)]
                return idx, perm
        idx = len(self.reps_nat)
        self.reps_nat.append(adj_to_nat(adj))
        self.reps_adj.append(list(adj))
        self.reps_nx.append(G)
        self.by_sig[sig].append(idx)
        return idx, list(range(n))

def generate_attach_step(n_prev, parents_adj, emin_next, D=9):
    """Enumerate ALL degree-<=3 attachments (including d=0 when e_prev >= emin_next!) from parents_adj,
    emitting an explicit certificate for every (parent_idx, N) pair:
      - ('deg_gt', v) if attaching exceeds D
      - ('c8', cyc8) if a C8 is created
      - ('dense7', S7) if a 7-set has >= 18 edges
      - ('iso', rep_idx, perm) mapping to canonical (n_prev+1)-vertex bank!
    """
    n_next = n_prev + 1
    bank = IsoCanonBank(n_next)
    certs = []  # list of (parent_idx, N_tuple, cert_tuple)
    counts = Counter()

    for pidx, padj in enumerate(parents_adj):
        ep = adj_edge_count(padj)
        dmin = max(0, emin_next - ep)
        for d in range(dmin, 4):
            for N_tup in itertools.combinations(range(n_prev), d):
                # Build child graph
                cadj = list(padj) + [0]
                over_v = None
                for u in N_tup:
                    cadj[u] |= 1 << n_prev
                    cadj[n_prev] |= 1 << u
                    if cadj[u].bit_count() > D and over_v is None:
                        over_v = u
                if over_v is not None:
                    certs.append((pidx, N_tup, ("deg_gt", over_v)))
                    counts["deg_gt"] += 1
                    continue
                # Fast C8 check through new vertex n_prev (since parent is already C8-free!)
                c8 = find_c8_containing_vertex(n_next, cadj, n_prev)
                if c8 is not None:
                    certs.append((pidx, N_tup, ("c8", c8)))
                    counts["c8"] += 1
                    continue
                # Dense-7 check (only 7-sets containing new vertex n_prev, since parent is already dense-free!)
                # Actually checking all 7-sets containing n_prev: C(n_prev, 6)
                d7 = None
                if ep + d >= 18:
                    for comb6 in itertools.combinations(range(n_prev), 6):
                        vm = (1 << n_prev)
                        for v in comb6:
                            vm |= 1 << v
                        ec = (d if all((vm >> u) & 1 for u in N_tup) else (cadj[n_prev] & vm).bit_count())
                        ec_tot = (ec + sum((cadj[v] & vm).bit_count() for v in comb6)) // 2
                        if ec_tot >= 18:
                            d7 = list(comb6) + [n_prev]
                            break
                if d7 is not None:
                    certs.append((pidx, N_tup, ("dense7", d7)))
                    counts["dense7"] += 1
                    continue
                rep_idx, perm = bank.register_or_match(cadj)
                certs.append((pidx, N_tup, ("iso", rep_idx, perm)))
                counts["iso"] += 1

    return certs, bank, counts

def verify_attach_step(n_prev, parents_nat, emin_next, certs, child_reps_nat, D=9):
    """Pure kernel-style verifier for ALL (parent_idx, N) attachments."""
    n_next = n_prev + 1
    expected = set()
    for pidx, pA in enumerate(parents_nat):
        ep = sum(1 for i in range(n_prev) for j in range(i + 1, n_prev) if nat_has(pA, i, j))
        dmin = max(0, emin_next - ep)
        for d in range(dmin, 4):
            for N_tup in itertools.combinations(range(n_prev), d):
                expected.add((pidx, N_tup))
    seen = set()
    for pidx, N_tup, cert in certs:
        key = (pidx, N_tup)
        if key in seen or key not in expected:
            return False, f"unexpected or duplicate attachment {key}"
        seen.add(key)
        cA = parents_nat[pidx]
        for u in N_tup:
            cA = nat_add(cA, u, n_prev)
        tag = cert[0]
        if tag == "deg_gt":
            _, v = cert
            if not (0 <= v < n_next):
                return False, f"bad deg_gt vertex {v}"
            dv = sum(1 for u in range(n_next) if u != v and nat_has(cA, v, u))
            if not (dv > D):
                return False, f"deg_gt failed: deg({v})={dv} <= {D}"
        elif tag == "c8":
            _, c = cert
            if not verify_full_c8(n_next, cA, c):
                return False, f"bad C8 witness at {key}: {c}"
        elif tag == "dense7":
            _, S7 = cert
            if not verify_dense7(n_next, cA, S7):
                return False, f"bad dense7 witness at {key}: {S7}"
        elif tag == "iso":
            _, rep_idx, perm = cert
            if not (0 <= rep_idx < len(child_reps_nat)):
                return False, f"bad rep_idx {rep_idx}"
            if not verify_iso(n_next, cA, child_reps_nat[rep_idx], perm):
                return False, f"bad iso witness at {key} -> rep {rep_idx}"
        else:
            return False, f"unknown attach tag {tag}"
    if seen != expected:
        return False, f"missing {len(expected - seen)} attachments!"
    return True, {"verified": len(seen)}


# ==============================================================================
# END-TO-END PIPELINE RUNNER
# ==============================================================================

def run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                        use_dense7_in_9v=True, hereditary_sc_prune=True,
                        verbose=True):
    """Run full list-free Gate 0B pipeline + pure kernel-style verification end-to-end."""
    t_start = time.time()
    out = {"config": {
        "D": D, "emin9": emin9, "emin10": emin10, "emin11": emin11, "target": target,
        "use_dense7_in_9v": use_dense7_in_9v, "hereditary_sc_prune": hereditary_sc_prune,
    }}

    # --- Stage 0: SCCyc(9..15) ---
    t0 = time.time()
    sccyc_certs = {}
    sccyc_tot_leaves = 0
    sccyc_tot_forbs = 0
    for L in range(9, 16):
        tree, st = generate_sccyc_cert(L)
        ok = verify_sccyc_cert(L, tree)
        assert ok, f"SCCyc({L}) verification FAILED!"
        sccyc_certs[L] = st
        sccyc_tot_leaves += st["leaves"]
        sccyc_tot_forbs += st["forbs"]
    dt0 = time.time() - t0
    out["stage0_sccyc"] = {"per_L": sccyc_certs, "leaves": sccyc_tot_leaves, "forbs": sccyc_tot_forbs, "time": dt0}
    if verbose:
        print(f"[Stage 0] SCCyc(9..15): VERIFIED 7/7, total_leaves={sccyc_tot_leaves}, forbs={sccyc_tot_forbs} ({dt0:.3f}s)", flush=True)

    # --- Stage 1: NO-QH 9v e >= emin9 base tree ---
    t1 = time.time()
    root_trees, lab_survs_9, st9, w9, mods9 = generate_9v_base_tree(emin=emin9, use_dense7=use_dense7_in_9v, order_mode="lex")
    dt1_gen = time.time() - t1
    t1v = time.time()
    ok9, v9info = verify_9v_base_tree(root_trees, lab_survs_9, emin=emin9)
    assert ok9, f"9v base tree verification FAILED: {v9info}"
    dt1_ver = time.time() - t1v
    out["stage1_9v_tree"] = {
        "stats": st9, "weight": w9, "gen9lean_mods": mods9,
        "gen_time": dt1_gen, "ver_time": dt1_ver, "ver_info": v9info,
    }
    if verbose:
        print(f"[Stage 1] 9v e>={emin9} NO-QH tree (dense7={use_dense7_in_9v}): "
              f"nodes={st9['nodes']}, leaves={st9['leaves']} (deg={st9['deg']}, sum={st9['sum']}, d7={st9['dense7']}, surv={st9['surv']}), "
              f"forbs={st9['forbs']}, gen9lean_mods={mods9} | VERIFIED OK (gen {dt1_gen:.2f}s, ver {dt1_ver:.2f}s)", flush=True)

    # --- Stage 2: 9v canonicalisation + dense7 (if not pruned) + hereditary SC-cut + (2,5)[4,1] ---
    t2 = time.time()
    bank9 = IsoCanonBank(9)
    surv9_certs = []  # for each labelled survivor: ('dense7', S7) or ('iso', rep_idx, perm)
    n9_post_d7 = 0
    for idx, (_, A_nat) in enumerate(lab_survs_9):
        adj = nat_to_adj(9, A_nat)
        if not use_dense7_in_9v:
            d7 = find_dense7(9, adj)
            if d7 is not None:
                assert verify_dense7(9, A_nat, d7)
                surv9_certs.append(("dense7", d7))
                n9_post_d7 += 1
                continue
        ridx, perm = bank9.register_or_match(adj)
        assert verify_iso(9, A_nat, bank9.reps_nat[ridx], perm)
        surv9_certs.append(("iso", ridx, perm))

    # Hereditary SC-cut on canonical 9v reps
    sc9_certs = {}
    viable9_indices = []
    for ridx, adj in enumerate(bank9.reps_adj):
        if hereditary_sc_prune:
            sc = generate_sc_cut_cert(9, adj)
            if sc is not None:
                assert verify_sc_cut_cert(9, bank9.reps_nat[ridx], sc)
                sc9_certs[ridx] = sc
                continue
        viable9_indices.append(ridx)

    # Check (2,5) [4,1]: every viable 9v rep with e >= 22 paired with K3!
    part41_certs = {}
    if D == 9 and emin9 <= 22:
        for ridx in viable9_indices:
            adj9 = bank9.reps_adj[ridx]
            if adj_edge_count(adj9) >= 22:
                # Form disjoint union with K3 on vertices 9, 10, 11
                adj12 = list(adj9) + [0, 0, 0]
                for a, b in [(9, 10), (9, 11), (10, 11)]:
                    adj12[a] |= 1 << b
                    adj12[b] |= 1 << a
                sc = generate_sc_cut_cert(12, adj12)
                assert sc is not None and verify_sc_cut_cert(12, adj_to_nat(adj12), sc), "[4,1] 9v e>=22 + K3 failed SC-cut!"
                part41_certs[ridx] = sc

    dt2 = time.time() - t2
    out["stage2_9v_canon"] = {
        "labelled_survs": len(lab_survs_9), "post_dense7_closed": n9_post_d7,
        "canon_9v_all": len(bank9.reps_nat),
        "canon_9v_by_e": dict(sorted(Counter(adj_edge_count(a) for a in bank9.reps_adj).items())),
        "sc_cut_closed_9v": len(sc9_certs),
        "viable_9v": len(viable9_indices),
        "part41_closed": len(part41_certs),
        "time": dt2,
    }
    if verbose:
        print(f"[Stage 2] 9v canon: {len(lab_survs_9)} labelled -> {len(bank9.reps_nat)} dense-free iso classes "
              f"(SC-cut closed: {len(sc9_certs)}, viable: {len(viable9_indices)}); [4,1] closed: {len(part41_certs)} | VERIFIED OK ({dt2:.2f}s)", flush=True)

    # --- Stage 3: 9v -> 10v degree-<=3 attachment (incl. d=0) ---
    t3 = time.time()
    parents9_adj = [bank9.reps_adj[i] for i in viable9_indices]
    parents9_nat = [bank9.reps_nat[i] for i in viable9_indices]
    certs_9_10, bank10, cnt_9_10 = generate_attach_step(9, parents9_adj, emin10, D=D)
    dt3_gen = time.time() - t3
    t3v = time.time()
    ok_9_10, v10info = verify_attach_step(9, parents9_nat, emin10, certs_9_10, bank10.reps_nat, D=D)
    assert ok_9_10, f"9v->10v attachment verification FAILED: {v10info}"
    dt3_ver = time.time() - t3v

    # Hereditary SC-cut on canonical 10v reps + (2,5)[5] 10v e>=25 closure!
    t3c = time.time()
    sc10_certs = {}
    viable10_indices = []
    close10_e25 = {}
    for ridx, adj in enumerate(bank10.reps_adj):
        if hereditary_sc_prune:
            sc = generate_sc_cut_cert(10, adj)
            if sc is not None:
                assert verify_sc_cut_cert(10, bank10.reps_nat[ridx], sc)
                sc10_certs[ridx] = sc
                continue
        viable10_indices.append(ridx)
        # Close 10v e>=25 for (2,5)
        if D == 9 and adj_edge_count(adj) >= 25:
            sc = generate_sc_cut_cert(10, adj)
            if sc is not None:
                assert verify_sc_cut_cert(10, bank10.reps_nat[ridx], sc)
                close10_e25[ridx] = ("sc_cut", sc)
            else:
                d9 = generate_deg9_sat_cert(10, adj, D=D, target=target)
                qh = generate_qh25_cert(10, adj, target=target)
                assert d9 is not None and verify_deg9_sat_cert(10, bank10.reps_nat[ridx], d9, D=D, target=target)
                assert qh is not None and verify_qh25_cert(10, bank10.reps_nat[ridx], qh, target=target)
                close10_e25[ridx] = ("deg9_sat+qh25", d9, qh)
    dt3c = time.time() - t3c

    out["stage3_9v_to_10v"] = {
        "parents_9v": len(parents9_adj),
        "attachments_total": len(certs_9_10),
        "attach_counts": dict(cnt_9_10),
        "canon_10v_reached": len(bank10.reps_nat),
        "canon_10v_by_e": dict(sorted(Counter(adj_edge_count(a) for a in bank10.reps_adj).items())),
        "sc_cut_closed_10v": len(sc10_certs),
        "viable_10v": len(viable10_indices),
        "viable_10v_by_e": dict(sorted(Counter(adj_edge_count(bank10.reps_adj[i]) for i in viable10_indices).items())),
        "e25_10v_closed": len(close10_e25),
        "gen_time": dt3_gen, "ver_time": dt3_ver, "sc_time": dt3c,
    }
    if verbose:
        print(f"[Stage 3] 9v->10v (e>={emin10}): {len(parents9_adj)} parents -> {len(certs_9_10)} attachments "
              f"{dict(cnt_9_10)} -> {len(bank10.reps_nat)} 10v iso classes "
              f"(SC-cut closed: {len(sc10_certs)}, viable: {len(viable10_indices)}; 10v e>=25 closed: {len(close10_e25)}) "
              f"| VERIFIED OK (gen {dt3_gen:.2f}s, ver {dt3_ver:.2f}s, sc {dt3c:.2f}s)", flush=True)

    # --- Stage 4: 10v -> 11v degree-<=3 attachment (incl. d=0) ---
    t4 = time.time()
    parents10_adj = [bank10.reps_adj[i] for i in viable10_indices]
    parents10_nat = [bank10.reps_nat[i] for i in viable10_indices]
    certs_10_11, bank11, cnt_10_11 = generate_attach_step(10, parents10_adj, emin11, D=D)
    dt4_gen = time.time() - t4
    t4v = time.time()
    ok_10_11, v11info = verify_attach_step(10, parents10_nat, emin11, certs_10_11, bank11.reps_nat, D=D)
    assert ok_10_11, f"10v->11v attachment verification FAILED: {v11info}"
    dt4_ver = time.time() - t4v

    # Classify & close ALL reached canonical 11v reps!
    t4c = time.time()
    close11 = {}
    c11_counts = Counter()
    e27_sc_only_open = 0
    post_sc_qh_survs = []  # named survivors after SC-cut + QH25 (should be the 3 idx 0, 1, 9!)
    still_open_11 = []

    for ridx, adj in enumerate(bank11.reps_adj):
        e = adj_edge_count(adj)
        A_nat = bank11.reps_nat[ridx]
        # 1. Try SC-cut first (mandatory for e >= 27 to prove U_sc(11) <= 26 WITHOUT QH!)
        sc = generate_sc_cut_cert(11, adj)
        if sc is not None:
            assert verify_sc_cut_cert(11, A_nat, sc)
            close11[ridx] = ("sc_cut", sc)
            c11_counts[(e, "sc_cut")] += 1
            continue
        if e >= 27:
            e27_sc_only_open += 1
        # 2. Try (2,5)-QH and Deg9SatEdge
        qh = generate_qh25_cert(11, adj, target=target) if D == 9 else None
        d9 = generate_deg9_sat_cert(11, adj, D=D, target=target) if D == 9 else None
        if qh is not None:
            assert verify_qh25_cert(11, A_nat, qh, target=target)
            # Also note if d9 closes it even more cheaply!
            if d9 is not None:
                assert verify_deg9_sat_cert(11, A_nat, d9, D=D, target=target)
                close11[ridx] = ("deg9_sat_also_qh", d9, qh)
                c11_counts[(e, "deg9_sat_also_qh")] += 1
            else:
                close11[ridx] = ("qh25", qh)
                c11_counts[(e, "qh25")] += 1
            continue
        # Survived BOTH SC-cut and QH25 -> must be one of the 3 named survivors!
        degs = sorted((adj[v].bit_count() for v in range(11)), reverse=True)
        hp = check_hub_prime_25(11, adj, D=D) if D == 9 else None
        if d9 is not None:
            assert verify_deg9_sat_cert(11, A_nat, d9, D=D, target=target)
            close11[ridx] = ("named_surv_deg9_sat", d9, hp)
            c11_counts[(e, "named_surv_deg9_sat")] += 1
            post_sc_qh_survs.append((ridx, e, degs, A_nat, d9, hp is not None))
        else:
            still_open_11.append((ridx, e, degs))
            c11_counts[(e, "OPEN")] += 1
    dt4c = time.time() - t4c

    out["stage4_10v_to_11v"] = {
        "parents_10v": len(parents10_adj),
        "attachments_total": len(certs_10_11),
        "attach_counts": dict(cnt_10_11),
        "canon_11v_reached": len(bank11.reps_nat),
        "canon_11v_by_e": dict(sorted(Counter(adj_edge_count(a) for a in bank11.reps_adj).items())),
        "close_counts": {f"e{k[0]}_{k[1]}": v for k, v in sorted(c11_counts.items())},
        "u_sc_11_le_26_open": e27_sc_only_open,
        "post_sc_qh_named_survs": [(r, e, d, hp_ok) for r, e, d, _, _, hp_ok in post_sc_qh_survs],
        "still_open": len(still_open_11),
        "gen_time": dt4_gen, "ver_time": dt4_ver, "close_time": dt4c,
    }

    # --- Compute totals & module projection (<= 100 leaves/module) ---
    tot_leaves = (
        sccyc_tot_leaves
        + st9["leaves"]
        + len(lab_survs_9)
        + len(sc9_certs) + len(part41_certs)
        + len(certs_9_10)
        + len(sc10_certs) + len(close10_e25)
        + len(certs_10_11)
        + len(bank11.reps_nat)
    )
    # Module projection (conservative, matching K4D10Z gen9lean + <= 100 leaves/mod packing):
    # - SCCyc(9..15): 2 mods (Checker/Sound + 7 certs, 15 leaves total)
    # - 9v base tree: exact gen9lean_mods (L=400, <=100 leaves/mod) + Root/Roots/Sound/Chk (4 mods)
    # - 9v canon & SC-cut: ceil(lab_survs_9 / 100) + ceil((len(sc9_certs) + len(part41_certs)) / 25)
    # - 9v->10v attachments: ceil(len(certs_9_10) / 100) + 10v SC-cut ceil(len(sc10_certs) / 25) + 1 (10v e=25)
    # - 10v->11v attachments: ceil(len(certs_10_11) / 100)
    # - 11v closure: SC-cut ceil(n_sc11 / 25) + Deg9SatEdge ceil(n_d9 / 25) + QH25 ceil(n_qh / 5)
    #   (conservative: at most 25 SC-cut certs/mod and at most 5 11v-QH certs/mod to stay well under 1000 MiB!)
    # - Shared Mathlib bridges (DeltaLe3, SC-cut soundness, pure-math 7+6/7+7/8+6/[3,3]/[3,2], Cell25/Cell16 assembly): ~15 mods
    n_sc11 = sum(v for (e, r), v in c11_counts.items() if r == "sc_cut")
    n_d9_11 = sum(v for (e, r), v in c11_counts.items() if r in ("deg9_sat_also_qh", "named_surv_deg9_sat"))
    n_qh_11 = sum(v for (e, r), v in c11_counts.items() if r == "qh25")
    mod_breakdown = {
        "sccyc_9_15": 2,
        "base_9v_tree": mods9 + 4,
        "canon_9v_and_sc": math.ceil(len(lab_survs_9) / 100) + max(1, math.ceil((len(sc9_certs) + len(part41_certs)) / 25)),
        "attach_9_to_10": math.ceil(len(certs_9_10) / 100),
        "sc_10v_and_e25": max(1, math.ceil(len(sc10_certs) / 25)) + max(1, len(close10_e25)),
        "attach_10_to_11": math.ceil(len(certs_10_11) / 100),
        "close_11v_sc": max(1, math.ceil(n_sc11 / 25)) if n_sc11 else 0,
        "close_11v_deg9sat": max(1, math.ceil(n_d9_11 / 25)) if n_d9_11 else 0,
        "close_11v_qh25": max(1, math.ceil(n_qh_11 / 5)) if n_qh_11 else 0,
        "bridges_and_dispatch": 20,
    }
    tot_mods = sum(mod_breakdown.values())
    dt_tot = time.time() - t_start
    rss_kib = get_vmhwm_kib()

    out["totals"] = {
        "total_leaves": tot_leaves,
        "closure_pct": 100.0 if (len(still_open_11) == 0 and e27_sc_only_open == 0) else 0.0,
        "runtime_sec": dt_tot,
        "peak_rss_kib": rss_kib,
        "peak_rss_mib": rss_kib / 1024.0,
        "module_breakdown": mod_breakdown,
        "projected_modules": tot_mods,
    }
    if verbose:
        print(f"[Stage 4] 10v->11v (e>={emin11}): {len(parents10_adj)} parents -> {len(certs_10_11)} attachments "
              f"{dict(cnt_10_11)} -> {len(bank11.reps_nat)} 11v iso classes | VERIFIED OK (gen {dt4_gen:.2f}s, ver {dt4_ver:.2f}s, close {dt4c:.2f}s)", flush=True)
        print(f"          11v closures: {dict(sorted(c11_counts.items()))}", flush=True)
        print(f"          U_sc(11) <= 26 (e>=27 SC-cut only): {'PROVED (0 open)' if e27_sc_only_open == 0 else f'FAIL ({e27_sc_only_open} open)'}", flush=True)
        print(f"          Named 11v post-(SC+QH) survivors ({len(post_sc_qh_survs)}): "
              f"{[(r, e, d, 'Hub_ok=' + str(h)) for r, e, d, _, _, h in post_sc_qh_survs]}", flush=True)
        print(f"          TOTAL: leaves={tot_leaves}, open={len(still_open_11)}, closure={out['totals']['closure_pct']:.1f}%, "
              f"projected_modules={tot_mods} {mod_breakdown}, time={dt_tot:.2f}s, peak_RSS={rss_kib/1024:.1f} MiB", flush=True)

    return out, {
        "sccyc_certs": sccyc_certs,
        "bank9": bank9, "viable9_indices": viable9_indices, "sc9_certs": sc9_certs, "part41_certs": part41_certs,
        "bank10": bank10, "viable10_indices": viable10_indices, "sc10_certs": sc10_certs, "close10_e25": close10_e25,
        "bank11": bank11, "close11": close11, "post_sc_qh_survs": post_sc_qh_survs,
        "certs_9_10": certs_9_10, "certs_10_11": certs_10_11,
        "root_trees_sample": root_trees[:3],
    }


if __name__ == "__main__":
    print("=== GATE 0B MODE A: Hereditary SC-cut + early dense7 (RECOMMENDED) ===", flush=True)
    res_rec, data_rec = run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                                            use_dense7_in_9v=True, hereditary_sc_prune=True, verbose=True)

    print("\n=== GATE 0B MODE B: Critique baseline (NO early dense7, NO hereditary SC-cut) ===", flush=True)
    res_base, data_base = run_gate0b_pipeline(D=9, emin9=19, emin10=22, emin11=25, target=43,
                                              use_dense7_in_9v=False, hereditary_sc_prune=False, verbose=True)

    with open("/tmp/k4d9_0b/gate0b_summary.txt", "w") as f:
        f.write("Neon gate-0B work, not a proof; native review pending\n")
        f.write(json.dumps({"recommended": res_rec, "baseline": res_base}, indent=2) + "\n")
    print("\nSaved /tmp/k4d9_0b/gate0b_summary.txt", flush=True)
