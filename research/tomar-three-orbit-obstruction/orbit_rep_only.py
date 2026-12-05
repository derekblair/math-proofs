from orbit_decompose import orbit_reduce,data_of
from pathlib import Path
from collections import Counter
import json
out=[]
for st in ('F3','CYCLIC'):
    U={tuple(sorted(tuple(x[9*i:9*i+9])for i in range(3)))for l in Path(st+'-ORBITS-TRIPLES.txt').read_text().splitlines() if (x:=list(map(int,l.split())))}
    H=Counter();rep=0
    for i,(x,m) in enumerate(orbit_reduce(st=='CYCLIC',U),1):
        F,Ct,Cr,A,C=data_of(x,st=='CYCLIC')
        H[tuple(C)]+=m;rep+=1
        if C==[9,9,9]:continue
        tr=[(a,b,c)for a in range(27) for b in A[a] if a<b for c in A[b]&A[a] if b<c]
        out.append((st,i,m,C,x,Ct,tr))
    print(st,rep,H)
Path('ORBITS-REPS.json').write_text(json.dumps(out)+'\n')
with open('orb-reps.txt','w')as f:
    print(len(out),file=f)
    for st,i,m,C,x,Ct,tri in out:
       print(st,i,m,len(tri),file=f)
       for X in Ct:
           for t in X: print(*t,file=f)
       for t in tri:print(*t,file=f)
