#!/usr/bin/env python3
"""Independent exact RS syndrome-audit fixtures; standard library only."""
from itertools import combinations

F9 = ((0,1,9,14,15,16,23,24,25,32,33,55,63),
 ((0,1),(0,9),(0,32),(0,55),(0,63),(1,2),(1,10),(1,33),(1,56),(2,34),
  (5,6),(5,14),(6,7),(6,15),(7,16),(7,62),(8,9),(8,63),(9,10),(9,18),
  (9,41),(10,42),(13,14),(13,22),(14,15),(14,23),(14,46),(15,16),(15,24),
  (15,47),(16,17),(16,25),(16,48),(17,18),(17,26),(22,23),(22,31),(23,24),
  (23,32),(23,55),(24,25),(24,33),(24,56),(25,26),(25,34),(25,57),(31,32),
  (31,63),(32,33),(32,41),(33,34),(33,42),(46,47),(46,55),(47,48),(54,55),
  (54,63),(55,56),(56,57),(62,63)))
F18 = ((0,1,16,17,18,30,31,32,46,47,48,49,63),
 ((0,1),(0,18),(0,32),(0,46),(0,63),(1,2),(1,19),(1,33),(1,47),(2,3),(2,34),
  (2,48),(3,35),(3,49),(12,13),(12,30),(13,14),(13,31),(14,32),(14,46),(15,16),
  (15,47),(16,17),(16,34),(16,48),(16,62),(17,18),(17,35),(17,49),(17,63),
  (18,19),(18,36),(18,50),(28,29),(28,46),(29,30),(29,47),(30,31),(30,48),
  (30,62),(31,32),(31,49),(31,63),(32,33),(32,50),(35,36),(45,46),(45,63),
  (46,47),(47,48),(48,49),(49,50),(62,63)))

def mul(x,y):
    out=0
    while y:
        if y&1: out^=x
        y>>=1; x<<=1
        if x&256: x^=0x11b
    return out
def xor(xs):
    z=0
    for c in xs:z^=c
    return z
def r2(rows):
    a=[list(x) for x in rows]; n=len(a[0]); d=0
    for j in range(n):
        k=next((i for i in range(d,len(a)) if a[i][j]),None)
        if k is None: continue
        a[d],a[k]=a[k],a[d]; z=next(x for x in range(1,256) if mul(x,a[d][j])==1)
        a[d]=[mul(z,x) for x in a[d]]
        for i in range(d+1,len(a)):
            k=a[i][j]
            if k: a[i]=[x^mul(k,y) for x,y in zip(a[i],a[d])]
        d+=1
    return d
def row_GF(S):
    out=[0]*64
    for i in S:
        z=1
        for j in S:
            if i!=j: z=mul(z,i^j)
        out[i]=next(w for w in range(1,256) if mul(z,w)==1)
    return out
def verify_fixture(off,fixture,nE,nV):
    A,E=fixture
    V=sorted(set(x for e in E for x in e))
    assert len(V)==nV and len(E)==len(set(E))==nE and len(A)==len(set(A))==13
    assert set(A)<=set(V)
    assert all(0<=a<b<64 and (b-a)%64 in (1,63,off,64-off,32) for a,b in E)
    adj={x:0 for x in V}
    for x,y in E: adj[x]|=1<<y; adj[y]|=1<<x
    T=sum(1<<x for x in A)
    cuts=0
    for k in range(5):
        for F in combinations(V,k):
            ban=sum(1<<x for x in F)
            need=T&~ban; todo=need&-need; seen=todo
            while todo:
                bit=todo&-todo; todo^=bit
                new=adj[bit.bit_length()-1]&~(seen|ban)
                seen|=new;todo|=new
            assert not (need&~seen)
            cuts+=1
    H=[row_GF({(a+t)%64 for a in A}) for t in range(52)]
    mon=[1]*64
    for k in range(12):
        assert all(xor(mul(x,y) for x,y in zip(h,mon))==0 for h in H)
        mon=[mul(x,i) for i,x in enumerate(mon)]
    assert r2(H)==52
    print('offset, exact capture subsets, rank, private B, public B:',off,cuts,r2(H),
          nE*52*32,(nV*52+64)*32)

def rr(A,q=5):
    B=[[x%q for x in a] for a in A]; d=0
    for j in range(len(B[0])):
        k=next((i for i in range(d,len(B)) if B[i][j]),None)
        if k is None: continue
        B[d],B[k]=B[k],B[d]; z=pow(B[d][j],-1,q)
        B[d]=[z*x%q for x in B[d]]
        for i in range(d+1,len(B)):
            k=B[i][j]
            B[i]=[(x-k*y)%q for x,y in zip(B[i],B[d])]
        d+=1
    return d

def toy(fail=False):
    # F5 [4,2] from words (a+bi). H=(1,-2,1,0),(0,1,-2,1).
    H=[(1,-2,1,0),(0,1,-2,1)]
    specs=[(0,((0,1),(1,2)) if fail else ((0,1),(0,2),(1,2))), (1,((1,2),(1,3),(2,3)))]
    m=4+sum(len(e) for _,e in specs)
    def make(c):
        M=[]; k=4
        if c is not None:
            x=[0]*m; x[c]=1; M.append(x)
        for j,E in specs:
            # Publish q_{j,i}, and each incident raw mask from a captured node.
            for i in range(j,j+3):
                x=[0]*m;x[i]=H[j][i]
                for ss,(a,b) in enumerate(E,k):
                    if i==a:x[ss]=1
                    if i==b:x[ss]=-1
                M.append(x)
            for ss,e in enumerate(E,k):
                if c in e:
                    x=[0]*m;x[ss]=1;M.append(x)
            k+=len(E)
        # Last four public values are X+U, with X regarded as a translate.
        for i in range(4):
            M.append([int(j==i) for j in range(m)])
        return M
    out=[]
    C=[tuple((a+b*i)%5 for i in range(4)) for a in range(5) for b in range(5)]
    for c in (None,0,1,2,3):
        M=make(c); r=rr(M)
        for delta in C:
            if c is not None and delta[c]:continue
            v=[0]*(len(M)-4)+list(delta)
            out.append((c,delta,rr([a+[z] for a,z in zip(M,v)])==r))
    return out

if __name__=='__main__':
    verify_fixture(9,F9,60,35)
    verify_fixture(18,F18,53,29)
    # Confirm the combined-view image is invariant, not just marginal sums.
    assert all(ok for _,_,ok in toy())
    assert any(c==1 and not ok for c,_,ok in toy(fail=True))
    print('F5 exact joint-view translations:',len(toy()),'; disconnected residual negative control passes.')
