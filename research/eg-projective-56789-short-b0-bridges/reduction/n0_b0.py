from geom import *
from glue_quick import extend
import sys
N=(9,0); A=(9,3); B=(7,0)
for r in map(int,sys.argv[1:]):
    T=(N,A,*([B]*r),*((A,) if r<=3 else ()))
    ds=tuple(d for d,m in T[:3])
    G,F,C=patch([(0,1,2)]*2,{(1,i):d-2 for i,d in enumerate(ds)},{0},ds)
    checks=defaultdict(Counter); outcomes=Counter()
    def walk(G,F,M,prev,last):
        i=len(F)
        if i==len(T):
            outcomes['survive']+=1
            if outcomes['survive']==1:
                print('EXAMPLE',r,{a:sorted(G[a]) for a in range(len(G))},dict(F),M,flush=True)
            return
        corner,=(F[0]&F[last])-F[prev]
        if any(corner in A for j,A in F.items() if j not in (0,last)):return
        extend(G,F,M,*T[i],(0,last),tuple(j for j in F if j not in (0,last)),corner,checks[i],
               lambda H,Q,M,E:walk(H,Q,M,last,i))
    CYC=cycles(G)
    for marks in combinations(F[1]-(F[0]|F[2]),3):
        M=sum(1<<j for j in marks)
        if any(target(d,(b&M).bit_count()) for b,d in CYC): continue
        walk(G,F,M,1,2)
    print(r,dict(checks),outcomes,flush=True)
    assert not outcomes
    assert tuple(c["extension","tested"] for c in checks.values())=={1:(5600,),2:(140,17120),3:(140,740,46080),4:(140,740,2760)}[r]
