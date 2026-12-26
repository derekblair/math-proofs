# Exploratory: empirical H_mass ratio  (avg over roots of small cycle-rich component mass / Delta^{t-1}) / (t*eps)
# on the small true-clique families of lemma51_audit (+ random thinned / greedy cliques). Not a proof of anything.
import sys, random
from fractions import Fraction as Fr
import cprime_audit as C
LA, g = C.LA, C.g
def probe(adj, H, t, eta):
    I = C.Inst(adj, H, t); D = I.Delta
    eps = Fr(3, 2) - Fr(len(I.E), D**t)
    sig = Fr(1, 2)*(Fr(1, 2) - eta)**(t-1); tot = 0; nroot = 0; nsm = 0
    for v in I.S:
        R = I.root(v, eta); nroot += 1
        for K in R.comps:
            dbar = Fr(sum(len(R.adjL1[a]) for a in K), len(K))
            if len(K) < sig*D**(t-1) and dbar >= (Fr(1, 2) - eta)*D: tot += len(K); nsm += 1
    mass = Fr(tot, nroot*D**(t-1)) if nroot else 0
    return eps, mass, nsm, D, len(I.E)
if __name__ == '__main__':
    seed, Nr, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); fam = LA.fams(t)
    rows = []
    def go(nm, adj, H):
        for eta in (Fr(1, 6), Fr(1, 4)):
            eps, mass, nsm, D, nE = probe(adj, H, t, eta)
            rows.append((nm, str(eta), float(eps), float(mass), nsm, D, nE, float(mass/(t*eps)) if eps > 0 else None))
    for nm, adj in fam: go(nm, adj, list(g.edges_of(adj)))
    for it in range(Nr):
        adj = LA.rand_graph(rng.randint(10, 36), rng.randint(3, 6), rng.uniform(.3, .95), rng); H = max((LA.greedy_clique(adj, t, rng) for _ in range(4)), key=len)
        if len(H) >= 3: go('rand%d' % it, adj, H)
    for r in rows:
        if r[3] > 0: print(r)
    pos = [r for r in rows if r[7] is not None and r[3] > 0]
    print('t', t, 'instances', len(rows)//2, 'with small cycle-rich mass>0:', len(pos), 'max mass/(t eps):', max((r[7] for r in pos), default=0), 'min eps among them:', min((r[2] for r in pos), default=None))
