# INDEP0AB unions.py -- build disjoint unions for the multi-component partitions of cells (2,5) and (1,6):
#  (2,5)[3,2]: Q1 7v e in {15,16,17} (+) Q2 5v e in {8,9,10} with e1+e2 >= 25; and K6 (+) K5
#  (2,5)[4,1]: 9v e >= 22 (+) K3 ;  (1,6)[3,3]: 7v e=17 (+) 7v e=17
import sys
def load(path, n, emin, emax):
    out = []
    for l in open(path):
        t = l.split()
        if int(t[0]) == n and emin <= int(t[1]) <= emax: out.append([int(x, 16) for x in t[2:2 + n]])
    return out
def ec(g): return sum(bin(x).count('1') for x in g) // 2
def conn(g):
    n = len(g); seen = 1; fr = 1
    while fr:
        nf = 0
        for i in range(n):
            if fr >> i & 1: nf |= g[i]
        nf &= ~seen; seen |= nf; fr = nf
    return seen == (1 << n) - 1
def union(g1, g2):
    n1 = len(g1); return g1 + [m << n1 for m in g2]
def emit(tag, g1, g2, f):
    g = union(g1, g2); f.write('%d %d %s # %s e1=%d e2=%d\n' % (len(g), ec(g), ' '.join('%x' % m for m in g), tag, ec(g1), ec(g2)))
all7 = sys.argv[1]; d9 = sys.argv[2]
G7 = [g for g in load(all7, 7, 15, 17) if conn(g)]
G5 = [g for g in load(all7, 5, 8, 10)]
G6 = [g for g in load(all7, 6, 15, 15)]
G9 = load(d9, 9, 22, 99)
K3 = [[6, 5, 3]]
with open(sys.argv[3], 'w') as f:
    for a in G7:
        for b in G5:
            if ec(a) + ec(b) >= 25: emit('[3,2]', a, b, f)
    for a in G6:
        for b in load(all7, 5, 10, 10): emit('[3,2]K6K5', a, b, f)
    for a in G9: emit('[4,1]', a, K3[0], f)
    G77 = [g for g in load(all7, 7, 17, 17) if conn(g)]
    for i, a in enumerate(G77):
        for b in G77[i:]: emit('[3,3]', a, b, f)
print('7v conn e15-17:', len(G7), ' 5v e8-10:', len(G5), ' 6v e15:', len(G6), ' 9v e>=22:', len(G9))
