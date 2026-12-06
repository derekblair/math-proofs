# QH certificate (mirror of k4d9/cell43/gen_link9.qhcert; native, Neon review pending)
import collections
def qhcert(q, cq, A=None):
    adj = collections.defaultdict(set)
    for a, b in cq: adj[a].add(b); adj[b].add(a)
    def P(k):
        D = {}
        def ext(p):
            if len(p) == k: D.setdefault((p[0], p[-1]), list(p)); return
            for w in sorted(adj[p[-1]]):
                if w not in p: ext(p + [w])
        for a in range(q): ext([a])
        return D
    P7 = P(7); P6 = P(6); mem = lambda S, a: (S >> a) & 1
    pw = []; idx = {}
    def use(p):
        t = tuple(p)
        if t not in idx: idx[t] = len(pw); pw.append(p)
    Lf = []
    for S in range(2 ** q):
        w = [p for (a, b), p in P7.items() if a != b and mem(S, a) and mem(S, b)]
        if w: use(w[0])
        else: Lf.append(S)
    Am = max(bin(S).count('1') for S in Lf)
    if A is not None and Am > A: return None
    for S in Lf:
        for T in Lf:
            if not all(mem(S, a) or mem(S, b) or mem(T, a) or mem(T, b) for a, b in cq): continue
            w = [p for (a, b), p in P6.items() if a != b and mem(S, a) and mem(T, b)]
            if not w: return None
            use(w[0])
    return pw, Lf, Am
def g6(s):
    s = s.strip(); n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        v = ord(ch) - 63; bits += [(v >> (5 - i)) & 1 for i in range(6)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E
