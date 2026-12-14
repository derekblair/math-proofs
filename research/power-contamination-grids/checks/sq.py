import itertools
from pc import closure
def separable(p):
    n=len(p)
    for pat in [(1,3,0,2),(2,0,3,1)]:
        for idx in itertools.combinations(range(n),4):
            v=[p[i] for i in idx]; o=sorted(range(4),key=lambda t:v[t]); r=[0]*4
            for a,b in enumerate(o): r[b]=a
            if tuple(r)==pat: return False
    return True
for k in range(1,6):
    N=2*k+1; good=0; mism=0
    for p in itertools.permutations(range(k+1)):
        S=[(2*p[j],2*j) for j in range(k+1)]
        c=closure(S,N,N); good+=c
        if c!=separable(p): mism+=1
    print(k,good,mism,flush=True)
