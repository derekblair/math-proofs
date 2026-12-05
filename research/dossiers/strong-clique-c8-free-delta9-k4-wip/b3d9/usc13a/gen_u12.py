"""Route (a') data for usc12' (every 7-sparse 12-set has <= 28 C-edges), mirroring the Lean checker exactly:
for each non-SC-cut bank11 parent P (index k) and every Nb in (List.range 11).sublists with |Nb| <= 5 and
ecnt 11 P + |Nb| >= 29: some x < 12 has deg 12 (child 11 P Nb) x > 9, or some c in W_k has c8B 12 (child 11 P Nb) c,
or Nb is in the residual list R_k (closed by an SC-cut certificate on the 12-vertex child). Writes u12data.pkl."""
import sys, pickle, itertools
sys.path.insert(0, '/workspace/research/STRC6/k4d9/neon_scripts/gate0b')
import gate0b as G
d = pickle.load(open('/workspace/research/STRC6/k4d9/lean_probe/gen0b/b0data.pkl', 'rb'))['data']
reps = d['bank11_reps']; c11 = d['close11']
def has(A, a, b): return (A >> (16 * a + b)) & 1
def add(A, a, b): return A | (1 << (16 * a + b)) | (1 << (16 * b + a))
def child(P, Nb):
    for u in Nb: P = add(P, u, 11)
    return P
def deg(n, A, v): return sum(1 for w in range(n) if has(A, v, w))
def ecnt(n, T): return sum(1 for i in range(n) for j in range(n) if i < j and has(T, i, j))
def nodup(c): return len(set(c)) == len(c)
def witOK(n, A, c): return len(c) == 8 and nodup(c) and all(x < n for x in c) and all(has(A, c[i + 1], c[(i + 2) % 8]) for i in range(7))
def c8B(m, A, c): return witOK(m, A, c) and has(A, c[0], c[1])
def sublists(l):  # Lean List.sublists order is irrelevant for `all`
    for r in range(len(l) + 1):
        for s in itertools.combinations(l, r): yield list(s)
def paths6(P, a, b):
    out = []
    def dfs(x, seen, path):
        if len(path) == 7:
            if x == b: out.append(list(path))
            return
        for y in range(11):
            if has(P, x, y) and y not in seen and (y != b or len(path) == 6):
                dfs(y, seen | {y}, path + [y])
            if out: return
    dfs(a, {a}, [a]); return out[0] if out else None
data = []; nres = 0; tot = 0
for k in range(len(reps)):
    if c11[k][0] == 'sc_cut': continue
    P = reps[k]; e = ecnt(11, P)
    W = []
    for a, b in itertools.combinations(range(11), 2):
        p = paths6(P, a, b)
        if p: W.append([11] + p)   # cycle 11, a, p1..p5, b
    R = []
    for Nb in sublists(list(range(11))):
        if len(Nb) > 5 or e + len(Nb) < 29: continue
        tot += 1
        A = child(P, Nb)
        if any(deg(12, A, x) > 9 for x in range(12)): continue
        if any(c8B(12, A, c) for c in W): continue
        R.append(Nb)
    rc = []
    for Nb in R:
        A = child(P, Nb); adj = G.nat_to_adj(12, A)
        sc = G.generate_sc_cut_cert(12, adj); assert sc is not None and G.verify_sc_cut_cert(12, A, sc), (k, Nb)
        rc.append((Nb, A, sc))
    nres += len(R)
    data.append({'k': k, 'P': P, 'e': e, 'W': W, 'R': rc})
    print(k, e, 'W', len(W), 'R', [r[0] for r in rc], flush=True)
pickle.dump(data, open('u12data.pkl', 'wb'))
print('parents', len(data), 'attachments', tot, 'residual', nres)
