#!/usr/bin/env python3
"""Exact min monochromatic-color cost for triangle-supported K4-free graphs."""
import itertools, subprocess, sys
from collections import Counter, defaultdict
geng=sys.argv[1]
bests, witnesses, counts=defaultdict(int), {}, Counter()
for n in range(3,10):
    cmd=[geng,'-q','-c','-d2',str(n),f'{n}:13']
    for s in subprocess.check_output(cmd).splitlines():
        assert s[0]-63==n
        E=[]
        z=0
        a=[0]*n
        eid={}
        for j in range(1,n):
            for i in range(j):
                if (s[1+z//6]-63)>>(5-z%6)&1:
                    eid[i,j]=len(E); E.append((i,j)); a[i]|=1<<j; a[j]|=1<<i
                z+=1
        ts=[]
        for i,j in E:
            c=a[i]&a[j]
            if any(c>>u&1 and a[u]&c for u in range(n)): break
            for k in range(j+1,n):
                if c>>k&1: ts.append((1<<eid[i,j])|(1<<eid[i,k])|(1<<eid[j,k]))
        else:
            fire=0
            for t in ts: fire|=t
            e=len(E)
            if fire != (1<<e)-1: continue
            counts[n,e]+=1
            best=e
            def rec(blue):
                global best
                if blue.bit_count()>=best or any(blue&t==t for t in ts): return
                t=next((t for t in ts if not blue&t),0)
                if not t: best=blue.bit_count()
                else:
                    while t:
                        bit=t&-t; t-=bit
                        rec(blue|bit)
            rec(0)
            if best>bests[n,e]: bests[n,e]=best; witnesses[n,e]=s.decode()
for key in sorted(counts): print(*key,counts[key],bests[key],witnesses[key])
global_bound=[0]*14
for e in range(3,14):
    global_bound[e]=max(global_bound[e-1],max((v+global_bound[e-j] for (n,j),v in bests.items() if j<=e),default=0))
print('global max min valid blue by edge budget 0..13:',global_bound)
