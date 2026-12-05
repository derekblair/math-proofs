"""[HP] cap-set helpers: Holden sources, lift R2, independent cap checker. Points are tuples mod 3."""
import sys, itertools, numpy as np
sys.path.insert(0, '/workspace/research/HIGHPROFILE/refs/capset-constructions/code')
def enc(v):  # base-3 index, digit i = coordinate i
    return sum(int(d) % 3 * 3**i for i, d in enumerate(v))
def dec(x, m):
    return tuple((x // 3**i) % 3 for i in range(m))
def is_cap(points):
    """Independent check: no three distinct points x,y,z with x+y+z=0 (i.e. z = -(x+y))."""
    P = np.array(sorted(set(map(tuple, points))), dtype=np.int64) % 3
    n, d = P.shape
    w = 3 ** np.arange(d)
    keys = set((P @ w).tolist())
    assert len(keys) == n
    for i in range(n):
        Z = (-(P[i] + P[i+1:])) % 3
        zk = Z @ w
        # third point z must differ from x and y: z==x iff y==x (excluded), so any hit is a line
        hits = [k for k in zk.tolist() if k in keys]
        if hits:
            return False, (tuple(P[i]),)
    return True, n
FIB_E = None
def carriers():
    E = [tuple((s if j == i else 0) for j in range(4)) for i in range(4) for s in (1, 2)]
    F = []
    for i in range(4):
        F.append([z for z in itertools.product(range(3), repeat=4) if z[i] == 0 and all(z[j] for j in range(4) if j != i)])
    return E, F
def lift(fibers):
    """fibers = [C, A1..A4] as lists of tuples in F3^m -> R2 cap in F3^(m+4), coords (z, v)."""
    E, F = carriers()
    out = [z + v for z in E for v in fibers[0]]
    for i in range(4):
        out += [z + v for z in F[i] for v in fibers[i+1]]
    return out
def holden236():
    from hill import hill_caps
    H, H2 = hill_caps()
    E6 = [tuple((s if j == i else 0) for j in range(6)) for i in range(6) for s in (1, 2)]
    return [(1,) + h for h in H] + [(0,) + e for e in E6] + [(2,) + h for h in H2]
def fibers_of(S, qidx):
    """Split symmetric cap S by the coordinates qidx (2 coords); returns [C, A1..A4] over remaining coords."""
    D = [(1, 0), (0, 1), (1, 1), (1, 2)]
    rest = [i for i in range(len(S[0])) if i not in qidx]
    fib = [[] for _ in range(5)]
    Sset = set(S)
    for p in S:
        q = tuple(p[i] for i in qidx); v = tuple(p[i] for i in rest)
        if q == (0, 0): fib[0].append(v)
        else:
            nq = tuple((-a) % 3 for a in q)
            for k, d in enumerate(D):
                if q == d: fib[k+1].append(v)
                elif nq == d: pass
    # symmetry check
    for p in S:
        g = list(p)
        for i in qidx: g[i] = (-g[i]) % 3
        assert tuple(g) in Sset, 'not symmetric'
    return fib
def write_fibers(fib, m, path):
    with open(path, 'w') as f:
        f.write(f"{m} {sum(map(len, fib))}\n")
        for g, L in enumerate(fib):
            for v in L: f.write(f"{g} {enc(v)}\n")
def read_fibers(path):
    L = open(path).read().split('\n')
    m = int(L[0].split()[0]); fib = [[] for _ in range(5)]
    for line in L[1:]:
        if line.strip():
            g, x = map(int, line.split()); fib[g].append(dec(x, m))
    return m, fib
if __name__ == '__main__':
    if sys.argv[1] == 'seed':
        S = holden236(); print('236 cap?', is_cap(S))
        fib = fibers_of(S, (5, 6)); print('fiber sizes', list(map(len, fib)), 'c+sum a =', sum(map(len, fib)))
        write_fibers(fib, 5, 'seed_m5_holden.txt')
        Lf = lift(fib); print('lift size', len(Lf), 'cap?', is_cap(Lf))
    elif sys.argv[1] == 'check':
        m, fib = read_fibers(sys.argv[2]); Lf = lift(fib)
        print('fiber sizes', list(map(len, fib)), 'lift size', len(Lf), 'dim', m + 4, 'cap?', is_cap(Lf))
