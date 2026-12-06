# Lemma K7C path facts: for every M ⊆ E(K7) with |M|<=3: J=K7-M is Hamilton-connected, and for every uv in M
# there is a u-v path with exactly 6 vertices in J.
import itertools
V=range(7); E=list(itertools.combinations(V,2))
def paths(J,a,b,k):
    for mid in itertools.permutations([v for v in V if v not in (a,b)],k-2):
        p=(a,)+mid+(b,)
        if all(tuple(sorted((p[i],p[i+1]))) in J for i in range(k-1)): return True
    return False
bad=0
for m in range(0,4):
    for M in itertools.combinations(E,m):
        J=set(E)-set(M)
        for a,b in itertools.combinations(V,2):
            if not paths(J,a,b,7): bad+=1; print('HC fail',M,a,b)
        for (u,v) in M:
            if not paths(J,u,v,6): bad+=1; print('P6 fail',M,u,v)
print('bad',bad)
