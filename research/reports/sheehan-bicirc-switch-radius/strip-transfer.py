"""Exploratory exact connectivity-transfer; counts by signed winding and switch cost."""
from collections import defaultdict, Counter
from itertools import combinations
from sys import argv

OFFSETS = (-1,0,1,2)
CHOICES = tuple(combinations(OFFSETS,2))

def spectrum(m):
    # Every previously chosen component is a path on processed left
    # vertices and right vertices. Record only its two open endpoints.
    right_last=[max((j-r)%m for r in OFFSETS) for j in range(m)]
    close=[[j for j in range(m) if right_last[j]==i] for i in range(m)]
    current={((), (), 0, 0):1}
    peak=0
    for i in range(m):
        nxt=defaultdict(int)
        for (deg, pairs, cost, wind), ways in current.items():
            d=dict(deg)
            match={}
            for a,b in pairs:
                match[a]=b
                match[b]=a
            for r,s in CHOICES:
                a,b=(i+r)%m,(i+s)%m
                da,db=d.get(a,0),d.get(b,0)
                if da==2 or db==2: continue
                e=d.copy()
                e[a]=da+1
                e[b]=db+1
                if any(e.get(j,0)!=2 for j in close[i]):continue
                if da==db==1 and match[a]==b:
                    if i!=m-1 or len(match)!=2:continue
                    p=()
                else:
                    if i==m-1:continue
                    mm=match.copy()
                    x,y=a,b
                    if da==1:
                        x=mm.pop(a)
                        del mm[x]
                    if db==1:
                        y=mm.pop(b)
                        del mm[y]
                    assert x!=y
                    mm[x]=y
                    mm[y]=x
                    p=tuple(sorted((x,y) for x,y in mm.items() if x<y))
                e=tuple(sorted((j,v) for j,v in e.items() if right_last[j]>i))
                nxt[e,p,cost+(r>0)+(s>0),wind+r+s+1]+=ways
        current=nxt
        peak=max(peak,len(current))
    assert all(not d and not p and w%m==0 for d,p,k,w in current)
    return {(k,w//m):v for (d,p,k,w),v in current.items()},peak

if __name__=="__main__":
    expect=[72,156,335,769,1752,4049,9522,22611,54191,130877]
    for m in range(4,int(argv[1])+1 if len(argv)>1 else 25):
        spec,peak=spectrum(m)
        f=Counter()
        for (k,w),v in spec.items():f[w]+=v
        if m<=13: assert sum(f.values())==expect[m-4]
        if m<=30:
            import importlib
            d=importlib.import_module('winding-distribution').exact_formula(m)
            s=Counter()
            for (k,t,c),v in d.items():
                if c==1:s[k]+=v
            assert dict(s)=={k:v for (k,w),v in spec.items() if w==1}
        print(m,sum(f.values()),[f[i] for i in range(5)],len(spec),peak,flush=True)
