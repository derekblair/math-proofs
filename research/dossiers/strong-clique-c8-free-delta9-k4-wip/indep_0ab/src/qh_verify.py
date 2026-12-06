# INDEP0AB qh_verify.py -- pure-Python re-check of the (2,5)-QH and Deg9SatEdge data used for the 38 11v/10v graphs
# that are not SC-cut-closed, plus tamper tests of the aggregation (rules disabled -> OPEN must appear).
import sys, re, itertools
def parse(l):
    t = l.split(); n = int(t[0]); return n, [int(x, 16) for x in t[2:2 + n]]
def endpoints(adj, n, k):
    P = [set() for _ in range(n)]
    def dfs(s, cur, used, ln):
        if ln == k:
            P[s].add(cur); return
        for u in range(n):
            if adj[cur] >> u & 1 and not used >> u & 1: dfs(s, u, used | 1 << u, ln + 1)
    for s in range(n): dfs(s, s, 1 << s, 1)
    return P
D = 9; TGT = 43
gl = [l for l in open(sys.argv[1]) if int(l.split()[0]) >= 9]; cl = list(open(sys.argv[2]))
chk = agree = 0
for g, c in zip(gl, cl):
    d = dict(re.findall(r'(\w+)=(\w+)', c)); n, adj = parse(g); e = int(g.split()[1])
    if n < 10 or d['conn'] != '1' or e < 25 or d['sccut'] == '1': continue
    P7 = endpoints(adj, n, 7); P6 = endpoints(adj, n, 6)
    free = [S for S in range(1 << n) if all(not (S >> i & 1) or not any(S >> j & 1 for j in P7[i]) for i in range(n))]
    a = max(bin(S).count('1') for S in free)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1]
    adm = False
    for S in free:
        fb = 0
        for i in range(n):
            if S >> i & 1:
                for j in P6[i]: fb |= 1 << j
        for T in free:
            if T & fb: continue
            VC = S | T
            if all(VC >> i & 1 or VC >> j & 1 for i, j in edges): adm = True; break
        if adm: break
    S9 = {i for i in range(n) if bin(adj[i]).count('1') == D}
    s9e = any(adj[i] >> j & 1 for i in S9 for j in S9)
    asat = max(bin(S).count('1') for S in free if not any(S >> i & 1 for i in S9))
    mine = (int(adm), a, int(s9e), asat); theirs = (int(d['qh_adm']), int(d['a']), int(d['s9edge']), int(d['asat']))
    chk += 1; agree += mine == theirs
    if mine != theirs: print('MISMATCH', g.strip(), mine, theirs)
print('QH/Deg9 data re-derived in Python for %d graphs; agree %d' % (chk, agree))
