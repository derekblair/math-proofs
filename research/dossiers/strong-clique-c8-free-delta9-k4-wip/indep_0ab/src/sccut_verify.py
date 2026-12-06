# INDEP0AB sccut_verify.py -- independent (pure Python, explicit DFS) verification of every SC-cut witness (wA,wB)
# reported by close.c; plus exhaustive negative re-check on graphs reported sccut=0 (optional, n<=11), plus
# perturbation test (single-vertex changes of witnesses).
import sys, re, itertools, random
def parse(gline):
    t = gline.split(); n = int(t[0]); return n, [int(x, 16) for x in t[2:2 + n]]
def path_counts(adj, S, a, b):
    """set of vertex-counts j of simple a..b paths inside S (j <= 8)"""
    out = set()
    def dfs(cur, used, ln):
        if ln > 8: return
        if cur == b: out.add(ln); return
        for u in S:
            if u not in used and (adj[cur] >> u & 1): dfs(u, used | {u}, ln + 1)
    dfs(a, {a}, 1); return out
def tau2(adj, S):
    E = [(i, j) for i, j in itertools.combinations(sorted(S), 2) if adj[i] >> j & 1]
    if not E: return False
    return not any(all(v in e for e in E) for v in S)
def valid(adj, A, B):
    if A & B or len(A) < 2 or len(B) < 2: return False
    if not tau2(adj, A) or not tau2(adj, B): return False
    PA = [path_counts(adj, A, a1, a2) for a1, a2 in itertools.combinations(sorted(A), 2)]
    PB = [path_counts(adj, B, b1, b2) for b1, b2 in itertools.combinations(sorted(B), 2)]
    for pa in PA:
        for pb in PB:
            if not any((8 - j) in pb for j in pa if 2 <= j <= 6): return False
    return True
def bits(x): return {i for i in range(16) if x >> i & 1}
gl = [l for l in open(sys.argv[1]) if int(l.split()[0]) >= int(sys.argv[3])]
cl = list(open(sys.argv[2]))
assert len(gl) == len(cl)
rng = random.Random(7)
ok = bad = 0; pert = pert_rej = 0; neg_checked = neg_found = 0
NEG = int(sys.argv[4]) if len(sys.argv) > 4 else 0
for g, c in zip(gl, cl):
    n, adj = parse(g); d = dict(re.findall(r'(\w+)=(\w+)', c))
    if d['sccut'] == '1':
        A, B = bits(int(d['wA'], 16)), bits(int(d['wB'], 16))
        if valid(adj, A, B): ok += 1
        else: bad += 1; print('INVALID WITNESS', g.strip(), c.strip())
        for _ in range(2):
            A2, B2 = set(A), set(B); v = rng.randrange(n)
            if v in A2: A2.discard(v); B2.add(v) if rng.random() < 0.5 else None
            elif v in B2: B2.discard(v); A2.add(v) if rng.random() < 0.5 else None
            else: (A2 if rng.random() < 0.5 else B2).add(v)
            pert += 1; pert_rej += (not valid(adj, A2, B2))
    elif NEG and n <= 11 and neg_checked < NEG and int(c.split()[1]) >= int(sys.argv[5]):
        neg_checked += 1; V = range(n); found = False
        for lab in itertools.product((0, 1, 2), repeat=n):
            A = {i for i in V if lab[i] == 1}; B = {i for i in V if lab[i] == 2}
            if len(A) < 2 or len(B) < 2 or min(A) > min(B): continue
            if valid(adj, A, B): found = True; break
        neg_found += found
        if found: print('NEGATIVE WRONG: witness exists for', g.strip())
print('witnesses valid %d invalid %d; perturbations %d rejected %d; negatives exhaustively re-checked %d, wrongly-negative %d' % (ok, bad, pert, pert_rej, neg_checked, neg_found))
