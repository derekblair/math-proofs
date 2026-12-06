from pathlib import Path
from collections import Counter
from math import factorial, prod
import sys

def shapes(total,left=9,cap=34):
    if not total:
        yield ()
    elif left:
        for m in range(min(cap,total),0,-1):
            for tail in shapes(total-m,left-1,m):
                yield (m,)+tail

def labelmass(q):
    c=Counter(q)
    c[0]=9-len(q)
    return factorial(9)//prod(factorial(v) for v in c.values())

def read(known,joint):
    B=set();C=set()
    for l in Path(known).read_text().splitlines():
        t = l.split()
        if t[0]=='known':
            q=tuple(sorted(map(int,t[2:]),reverse=True))
            assert q not in C;C.add(q)
            if t[1]=='0':B.add(q)
    mass={}
    for l in Path(joint).read_text().splitlines():
        if not l[0].isdigit():continue
        shape,orbit,cov,n,plans=l.split()
        q=tuple(sorted((int(i) for i in shape.rstrip(',').split(',')),reverse=True))
        assert q not in mass and q not in C and 0<int(cov)<=int(n)==labelmass(q)
        mass[q]=int(cov)
    return B,C,mass
B,C,P=read(*sys.argv[1:3])
r,over,positive,zero=0,0,0,0
total=0
for q in shapes(34):
    total+=labelmass(q)
    if q in C or q[-1]!=1 or len(q)<2:continue
    # Any singleton may be fixed as the last sorted slot.
    if not any(tuple(sorted(q[:i]+q[i+1:-1]+(q[i]+1,),reverse=True)) in B for i in range(len(q)-1)):continue
    m=labelmass(q);o=P.get(q,0)
    r+=m;over+=o;positive+=m>o;zero+=m==o
base=sum(map(labelmass,C))+sum(P.values())
assert (len(B),len(C),len(P),total,positive,zero,r,over,base)==(626,1423,1118,118030185,775,2,18866736,3084354,61602489)
print("independent",r-over,base+r-over,total)
