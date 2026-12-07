# kappa / twin-correlation costs of the PG(3,q) local realisation of the Escape-1 twin geometry (t = 4), exact by BFS.
# Levi graph: points (twins C(u)) -- lines (pool). In the Hadamard array each pool vertex has degree Delta in H with only
# p = q+1 neighbours in C(u); the rest of the 3-ball is treated as tree-like (best case for the array), so the only
# NB-walk collisions charged are those inside the design.
#   kappa_tw(u) = (#NB 3-walks u->C->pool  -  #distinct endpoints) / Delta^3      (t-1 = 3; LATERAL kappa = 1 - |N_3|/Delta^3)
#   array value (Neon E934-19): kappa = 1/r = 2 eps with r = Delta^2/|C|.
#   C_{u1,u2}: +-1 distance-profile correlation of two twins over the pool (+1 if both at the same distance 1 or 3).
import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e1_r8_design import pg3
from fractions import Fraction as F
from itertools import combinations
import random
viol = 0
for q in (2, 3, 5, 7):
    pts, lines = pg3(q); v = len(pts); D = q*q + q + 1; P = len(lines)
    inc = [[] for _ in range(v)]
    for i, L in enumerate(lines):
        for p in L: inc[p].append(i)
    u = 0; N1 = set(inc[u]); walks = {}; nwalk = 0; lvl2 = {}
    for L in inc[u]:
        for p in lines[L]:
            if p == u: continue
            lvl2[p] = lvl2.get(p, 0) + 1
            for L2 in inc[p]:
                if L2 == L: continue
                nwalk += 1; walks[L2] = walks.get(L2, 0) + 1
    ok2 = len(lvl2) == v - 1 and set(lvl2.values()) == {1}                  # no collisions at level 2
    ok3 = nwalk == q*D*(D - 1) and len(walks) == q*q*D and set(walks.values()) == {q + 1} and not (set(walks) & N1)
    loss = nwalk - len(walks); kap = F(loss, D**3); r = F(D*D, v)
    viol += (not ok2) + (not ok3) + (kap != F(q**3, D*D))
    rng = random.Random(q); prs = [tuple(rng.sample(range(v), 2)) for _ in range(300)]
    cs = []
    for a, b in prs:
        Sa, Sb = set(inc[a]), set(inc[b]); dis = len(Sa ^ Sb); cs.append(F(P - 2*dis, P))
    cform = 1 - F(4*(D - 1), P); viol += any(c != cform for c in cs)
    print(f"q={q}: Delta={D} |C|={v} r={float(r):.4f} | NB 3-walks via twins {nwalk}, distinct pool endpoints {len(walks)} (each hit q+1={q+1} times)"
          f" | kappa_tw = q^3/Delta^2 = {float(kap):.5f} vs array 1/r = {float(1/r):.5f} (ratio {float(kap*r):.4f} = q^3/|C|)"
          f" | eps_array=1/(2r)={float(1/(2*r)):.5f}, kappa_tw/eps = {float(kap*2*r):.4f}"
          f" | twin correlation C = 1 - 4(Delta-1)/|pool| = {float(cform):.4f} (array: 1); X3-type sum_pool p(p-1)/Delta^4 = {float(F(P*(q+1)*q, D**4)):.5f} vs 1/r^2 = {float(1/r**2):.5f}")
print("PG(3,q) cost checks, violations:", viol)
