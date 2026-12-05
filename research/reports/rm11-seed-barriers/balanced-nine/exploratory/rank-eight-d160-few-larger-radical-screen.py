#!/usr/bin/env python3
"""Apply the signed radical/XOR correlation bound to larger full-rank templates."""
from pathlib import Path
from runpy import run_path
from collections import defaultdict
import sys
M=run_path(str(Path(__file__).with_name("rank-eight-d160-size9-radical-capacity.py")))
T=int(sys.argv[1])
seen=set()
counts=defaultdict(lambda:[0,0,0])
for line in sys.stdin:
    z=line.split()
    if not z:continue
    if T in (5,7,9,11):
        s,r,w,k=map(int,z[:4]);assert r==7 and z[4]=='full'
        n=s-8
        E,S=tuple(map(int,z[5:5+n])),tuple(map(int,z[5+n:5+2*n]))
        assert len(z)==6+2*n
    elif T==13:
        s,k,x,y,a,b,cap,w=map(int,z)
        assert s in (9,10)
        E,S=((x,y),(a,b)) if y>=0 else ((x,),(a,))
    else:raise ValueError(T)
    key=s,w,k,E,S
    if key in seen:continue
    seen.add(key)
    v=[0]*128
    for x in (0,1,2,4,8,16,32,64):v[x]=1
    for x,b in zip(E,S):
        assert not v[x] and b in (-1,1)
        v[x]=b
    a=[(1-z)%3-1 for z in M['H'](v)]
    assert sum(bool(u) for u in a)==w
    assert (w-(60+3*T-s))%3==0
    need=2*k+2*(w-(60+3*T-s))//3
    lim=max(M['score'](k,a).values(),default=-127)
    maxp=min(T-k,(lim-need)//4)
    print(s,k,w,*E,*S,'need',need,'upper',lim,'pair-cap',maxp)
    c=counts[s,k];c[0]+=1;c[1]+=maxp<0;c[2]+=maxp==0
for key,c in sorted(counts.items()):print(*key,*c,file=sys.stderr)
