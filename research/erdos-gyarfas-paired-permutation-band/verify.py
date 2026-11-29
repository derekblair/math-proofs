#!/usr/bin/env python3
from itertools import combinations
from random import Random
R=Random(81855274)
def random_perm(s, force=None):
    p=list(range(s));R.shuffle(p)
    if force is not None:
        u,v=force; i=p.index(v);p[i],p[u]=p[u],p[i]
    return p
class Band:
    def __init__(self,s,T,r,P):
        self.s,self.T,self.r=s,T,r
        self.C=[random_perm(s) for _ in range(T)]
        self.G=[set() for _ in range(s*T)]
        self.starts={};self.M={};self.mates={}
        def add(a,b):self.G[a].add(b);self.G[b].add(a)
        def chart_edges(i,j,perm):
            p=[None]*s
            for x in range(s):p[self.C[i][x]]=self.C[j][perm[x]]
            assert sorted(p)==list(range(s))
            return p
        L=[chart_edges(i,i+1,list(range(s))) for i in range(T-1)]
        Q=[chart_edges(i,i+r,P[i]) for i in range(T-r)]
        for off,rows in [(1,L),(r,Q)]:
            for i,perm in enumerate(rows):
                for j,k in enumerate(perm):
                    a=s*i+j;b=s*(i+off)+k
                    m=len(self.G);self.G.append(set())
                    self.M[min(a,b),max(a,b)]=m
                    add(a,m);add(b,m)
                    self.starts.setdefault(a,[]).append(m)
        for a,ms in self.starts.items():
            if len(ms)==2:
                u,v=ms;add(u,v);self.mates[a,u]=v;self.mates[a,v]=u
        # Recover the common lag-one gauge using only actual matchings.
        Y=[self.C[0][:]]
        for p in L:Y.append([p[x] for x in Y[-1]])
        assert Y==self.C
        self.P=[]
        for i,q in enumerate(Q):
            self.P.append([Y[i+r].index(q[x]) for x in Y[i]])
        assert P==self.P
    def high(self,i,x):return i*self.s+self.C[i][x]
    def square(self,i,x):
        assert self.P[i][x]==x==self.P[i+1][x]
        return self.expand([self.high(j,x) for j in (i,i+1,i+1+self.r,i+self.r)])
    def rail(self,i,j,x,y):
        assert i<j and x!=y and self.P[i][x]==y==self.P[j][x]
        return [self.high(k,x) for k in range(i,j+1)]+[self.high(k,y) for k in range(j+self.r,i+self.r-1,-1)]
    def literal(self,V):
        assert len(set(V))==len(V)
        assert all(b in self.G[a] for a,b in zip(V,V[1:]+V[:1]))
        return len(V)
    def expand(self,C,drop=False,detours=()):
        assert len(set(C))==len(C)
        E=[self.M[min(a,b),max(a,b)] for a,b in zip(C,C[1:]+C[:1])]
        D=set(detours);W=[];sinks=[];mixed=[]
        for i,x in enumerate(C):
            u,v=E[i-1], E[i]
            W.append(u)
            if self.mates.get((x,u))==v:
                sinks.append(i)
                if drop:continue
            elif (x,u) in self.mates or (x,v) in self.mates:
                assert ((x,u) in self.mates)!=((x,v) in self.mates)
                mixed.append(i)
            if i in D and (x,u) in self.mates:
                a=self.mates[x,u];assert a not in E;W.append(a)
            W.append(x)
            if i in D and (x,v) in self.mates:
                a=self.mates[x,v];assert a not in E;W.append(a)
        assert D<=set(mixed)
        K=self.literal(W)
        assert K==2*len(C)-drop+len(D)
        return W,sinks,mixed
    def force_length(self,C,L):
        _,A,B=self.expand(C)
        assert len(A)==1 and len(B)==len(C)-2
        if L==2*len(C)-1:return self.expand(C,True)[0]
        return self.expand(C,False,B[:L-2*len(C)])[0]

count=0
for r in (2,3,5):
    for d in range(1,13):
        s=3; i=1; j=i+d;T=j+2*r+1
        P=[random_perm(s,(0,1) if k in (i,j) else None) for k in range(T-r)]
        H=Band(s,T,r,P);C=H.rail(i,j,0,1)
        _,A,B=H.expand(C);assert len(A)==1 and len(B)==2*d
        got=set()
        # Exact ALL choices at small separation; exact representative
        # for every length at larger separations.
        for k in range(len(B)+1):
            for S in (combinations(B,k) if d<=4 else [tuple(B[:k])]):
                for b in (False,True):
                    W,_,_=H.expand(C,b,S)
                    got.add(len(W));count+=1
        assert got==set(range(4*d+3,6*d+5))
print('Literal per-choice/subinterval cycle audit:',count,'simple cycles across lags 2,3,5 and distances 1..12')
for r in (2,3,5):
    P=[list(range(2))for _ in range(3)]
    H=Band(2,3+r,r,P);W,_,_=H.square(0,0)
    assert H.literal(W)==8
print('Fixed-map branch: actual C8 at lags 2,3,5')
for s in (2,3,4):
    for r in (2,3):
        T=15*4**(s-1)+2*r+1
        P=[random_perm(s,(0,1+R.randrange(s-1))) for _ in range(T-r)]
        H=Band(s,T,r,P);seen={}
        for j in range(s):
            a=15*4**j
            i=a if H.P[a][0] else a+1
            y=H.P[i][0];assert y!=0
            if y in seen:
                C=H.rail(seen[y],i,0,y);L=64*4**j
                W=H.force_length(C,L);assert H.literal(W)==L
                print('Arbitrary permutation theorem literal:',s,r,'layers',T,'simple dyadic',L)
                break
            seen[y]=i
        else:assert False
# Exhaust exact interval arithmetic, including d=1.
for d in range(1,10001):
    lo,hi=8*d+3,18*d+4
    assert 12*d+3<=12*d+4 and 2*lo<=hi
    L=1<<(lo-1).bit_length()
    assert lo<=L<=hi and (L<=12*d+4 or L>=12*d+3)
for p in range(1,10001):
    L=1<<(12*p).bit_length()
    k=(L-4+6*p-1)//(6*p)
    assert k>0 and 4*k*p+3<=L<=6*k*p+4
print('Four-term progression/period arithmetic replay (includes d=p=1)')
