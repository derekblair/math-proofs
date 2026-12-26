from drg_feas import mults
import sys
res=[]
for D in range(3,1001):
    for c3 in range((D+1)//2,D):
        n,o=mults([D,D-1,D-1],[1,1,c3])
        if abs(n-round(n))>1e-6: continue
        if all(abs(m-round(m))<1e-5 and m>0.5 for th,m in o):
            res.append((D,c3,round(n),n*D/2/D**3))
for r in res: print(r)
