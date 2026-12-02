"""Replay the exact integer bounds and the three labelled graph fixtures."""
from collections import deque
from itertools import combinations
from json import loads
from math import comb
from pathlib import Path

WORD=(0,1,0,1,0,1,0,0)
DEN=15000

def numerator(p,q):
    ans=0
    for m in range(256):
        if m & (m>>1):
            continue
        prod=1
        for j,t in enumerate(WORD):
            r=q if t else p
            prod *= r if m>>j&1 else DEN-r
        ans += prod
    return ans

def rates():
    pts=0
    for ts,base,a,b in ((range(-85,85,10),5000,11,20),(range(-100,100,10),5085,67,125)):
        for z in ts:
            p=base-9*(z+10)
            q=base+15*z
            assert 0 <= p <= DEN and 0 <= q <= DEN
            assert b*numerator(p,q) <= a*DEN**8
            pts+=1
    assert 11**1000*273**2712*16**136 < 20**1000*256**2712
    assert 67**1000*273**2720*16**160 < 125**1000*256**2720
    for a in range(8):
        for l in range(8):
            w=sum((a+3*j)%8 in (0,3,6) for j in range(l))
            assert abs(8*w-3*l)<=15
    return pts

def girth_at_least(adj,n,g):
    for u in range(n):
        for v in adj[u]:
            if v<u:
                continue
            todo=deque([(u,0)])
            seen={u}
            while todo:
                x,l=todo.popleft()
                if l>=g-2:
                    continue
                for y in adj[x]:
                    if x==u and y==v:
                        continue
                    if y==v:
                        return False
                    if y not in seen:
                        seen.add(y)
                        todo.append((y,l+1))
    return True

def gaps(k,d):
    for b in range(d//2+1):
        a=d-2*b
        for ii in combinations(range(k),b):
            choices=tuple(j for j in range(k) if j not in ii)
            for jj in combinations(choices,a):
                out=[3]*k
                for j in ii:
                    out[j]=1
                for j in jj:
                    out[j]=2
                yield out

def replay(f):
    n=f["n"]
    g=f["g"]
    red=f["red"]
    assert len(red)==n and set(red)==set(range(n))
    blue=list(range(n))
    adj=[set() for _ in range(n)]
    redmates=[0]*n
    for cyc in (blue,red):
        for j,x in enumerate(cyc):
            y=cyc[(j+1)%n]
            assert y not in adj[x]
            adj[x].add(y)
            adj[y].add(x)
            if cyc is red:
                redmates[x]|=1<<y
                redmates[y]|=1<<x
    assert all(len(a)==4 for a in adj) and girth_at_least(adj,n,g)
    planted={j for j in blue if j%8 in (0,3,6)}
    assert len(planted)==f["plant"]==3*n//8
    assert all(any(y in planted for y in ((x+n-1)%n,x,(x+1)%n)) for x in blue)
    assert all(not (redmates[x] & (sum(1<<y for y in planted))) for x in planted)
    total=0
    for k in range((n+2)//3,17*n//50+1):
        d=3*k-n
        here=0
        for G in gaps(k,d):
            partial=[0]
            for s in G[:-1]:
                partial.append(partial[-1]+s)
            for start in range(G[-1]):
                if start+partial[-1]>=n:
                    continue
                T=[x+start for x in partial]
                mask=sum(1<<x for x in T)
                assert any(redmates[x]&mask for x in T)
                here+=1
        expected=sum(comb(k,b)*comb(k-b,d-2*b) for b in range(d//2+1))
        assert here*k==n*expected
        total+=here
    assert total==f["tests"] and f["indep"]==0
    return [n,g,total,len(planted)]

if __name__=="__main__":
    print({"exact_grid_boxes":rates(),
           "fixtures":[replay(f) for f in loads(Path(__file__).with_name("planted-fixtures.json").read_text())]})
