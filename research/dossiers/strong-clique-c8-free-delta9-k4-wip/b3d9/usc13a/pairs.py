"""Route (a') sizing: per bank11 parent (non-SC-cut), hubs H = labels with parent C-degree >= 9 (attaching would exceed 9),
pairs P = {a,b} (non-hub) joined by a 6-edge path in the parent (attaching v to a and b closes a C8). Count attachments
Nb (subset of non-hubs, 29-e <= |Nb| <= 5) NOT containing a pair of P: these need an iso/other certificate."""
import sys, pickle, itertools
sys.path.insert(0, '/workspace/research/STRC6/k4d9/neon_scripts/gate0b')
from gate0b import nat_to_adj, adj_edge_count, find_c8_containing_vertex, IsoCanonBank, generate_sc_cut_cert
d = pickle.load(open('/workspace/research/STRC6/k4d9/lean_probe/gen0b/b0data.pkl', 'rb'))['data']
reps11 = d['bank11_reps']; c11 = d['close11']
idx = [i for i in range(len(reps11)) if c11[i][0] != 'sc_cut']
def path6(adj, n, a, b):
    def dfs(x, mask, L):
        if L == 6: return x == b
        m = adj[x] & ~mask
        while m:
            y = (m & -m).bit_length() - 1; m &= m - 1
            if y == b and L + 1 < 6: continue
            if dfs(y, mask | 1 << y, L + 1): return True
        return False
    return dfs(a, 1 << a, 0)
tot = res = 0; bank = IsoCanonBank(12); rows = []
for i in idx:
    adj = nat_to_adj(11, reps11[i]); e = adj_edge_count(adj)
    H = [x for x in range(11) if adj[x].bit_count() >= 9]
    NH = [x for x in range(11) if x not in H]
    P = {(a, b) for a, b in itertools.combinations(NH, 2) if path6(adj, 11, a, b)}
    r = 0; t = 0
    for k in range(29 - e, 6):
        for N in itertools.combinations(NH, k):
            t += 1
            if any((a, b) in P for a, b in itertools.combinations(N, 2)): continue
            r += 1
            cadj = list(adj) + [0]
            for u in N: cadj[u] |= 1 << 11; cadj[11] |= 1 << u
            c8 = find_c8_containing_vertex(12, cadj, 11)
            if c8 is None: bank.register_or_match(cadj)
    rows.append((i, e, len(H), len(P), t, r)); tot += t; res += r
for row in rows: print(row)
print('parents', len(idx), 'attachments(non-hub)', tot, 'not covered by pair-C8', res, 'iso classes', len(bank.reps_nat),
      'SC-cut', sum(1 for a in bank.reps_adj if generate_sc_cut_cert(12, a) is not None))
