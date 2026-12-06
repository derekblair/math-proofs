"""Deterministic modular rainbow 2-factor count in polynomial working space."""
from itertools import product

BETAS={3:152,4:111,7:61}
BOUNDS={3:2760,4:2823,7:2902}
DEN=2000

class Field:
    def __init__(self,q):
        assert q in BETAS
        if q!=4:
            self.add=[[ (a+b)%q for b in range(q)] for a in range(q)]
            self.mul=[[ (a*b)%q for b in range(q)] for a in range(q)]
        else:
            def m(a,b):
                z=0
                while b:
                    if b&1:z^=a
                    a<<=1;b>>=1
                    if a&4:a^=7
                return z
            self.add=[[a^b for b in range(q)] for a in range(q)]
            self.mul=[[m(a,b) for b in range(q)] for a in range(q)]
        self.neg=[self.add[a].index(0) for a in range(q)]
        self.inv=[None]+[self.mul[a].index(1) for a in range(1,q)]
        self.q=q
    def sub(self,a,b):return self.add[a][self.neg[b]]
    def weight(self,grid):
        P=[]
        for x in grid:
            z=1
            for y in grid:
                if x!=y:z=self.mul[z][self.sub(x,y)]
            P.append(self.inv[z])
        return P

def assignments(F,grid,weights,h):
    for ii in product(range(3),repeat=h):
        w=1
        for i in ii:w=F.mul[w][weights[i]]
        yield tuple(grid[i] for i in ii),w

def prepare(R,b):
    n=len(R)
    all_edges=set();pack=[]
    for E in R:
        H=[];L=[];B=[];seen=set()
        for x,y in E:
            assert 0<=x<n and 0<=y<n and x!=y and x not in seen and y not in seen
            e=tuple(sorted((x,y)));assert e not in all_edges
            all_edges.add(e);seen.update(e)
            x,y=e
            if x>=b:H.append((x-b,y-b))
            elif y<b:B.append((x,y))
            else:L.append((x,y-b))
        pack.append((H,L,B))
    return pack

def constants(pack,h,F):
    C=[]
    for A,_,_ in pack:
        s=0
        for x,y in A:s=F.add[s][F.mul[h[x]][h[y]]]
        C.append(s)
    return C

def tail_table(n,q):
    T=[[1]*(n+1)]
    for m in range(1,n+1):
        old=T[-1]
        T.append([(q-1)*old[k]+(old[k-1] if k else 0) for k in range(n+1)])
    return T

def choose(pack,b,F,grid,weights):
    n=len(pack);T=tail_table(n,F.q)
    H=n-b;a=[];cur=3**H*T[n][min(n,2*b)];trace=[]
    for j in range(n):
        hist=[0]*F.q
        for h,_ in assignments(F,grid,weights,H):
            C=constants(pack,h,F)
            z=sum(C[i]==x for i,x in enumerate(a))
            k=min(n-j,2*b-z)
            if k<0:continue
            T0=T[n-j-1][k];T1=T[n-j-1][k-1] if k else 0
            for v in range(F.q):hist[v]+=T1 if v==C[j] else T0
        assert sum(hist)==cur, (j,hist,cur)
        a.append(min(range(F.q),key=lambda v:hist[v]))
        cur=hist[a[-1]];trace.append((cur,F.q**(n-j-1)))
    return a,cur,trace

def coefficient_uni(C,P,h,F,grid,weights,b):
    target=2*b;answer=0
    for x,w in assignments(F,grid,weights,b):
        A=[1]+[0]*target
        for k,(_,L,B) in enumerate(P):
            l=t=0
            for u,v in L:l=F.add[l][F.mul[x[u]][h[v]]]
            for u,v in B:t=F.add[t][F.mul[x[u]][x[v]]]
            for i in range(target,-1,-1):
                s=F.mul[A[i]][C[k]]
                if i:s=F.add[s][F.mul[A[i-1]][l]]
                if i>=2:s=F.add[s][F.mul[A[i-2]][t]]
                A[i]=s
        answer=F.add[answer][F.mul[A[-1]][w]]
    return answer

def coefficient_dp(C,P,h,F,b):
    D={0:1}
    for k,(_,L,B) in enumerate(P):
        J=[((),0,C[k])]
        J.extend(((u,),1<<(2*u),h[v]) for u,v in L)
        J.extend(((u,v),(1<<(2*u))|(1<<(2*v)),1) for u,v in B)
        P0={}
        for s,a in D.items():
            for ix,dx,coeff in J:
                if not coeff or any((s>>(2*u))&3==2 for u in ix):continue
                dst=s+dx
                P0[dst]=F.add[P0.get(dst,0)][F.mul[coeff][a]]
        D=P0
    return D.get(sum(2<<(2*i) for i in range(b)),0)

def count(R,q,b=None,grid=(0,1,2),shift=None,audit=False):
    """Return residue field label and detail. F4 output asserted to lie in F2."""
    n=len(R);F=Field(q);weights=F.weight(grid)
    assert len(set(grid))==3 and all(0<=x<q for x in grid)
    if b is None:b=BETAS[q]*n//DEN
    assert 0<=b<=n
    P=prepare(R,b)
    if shift is None:shift,bound,trace=choose(P,b,F,grid,weights)
    else:bound=None;trace=[]
    assert len(shift)==n and all(0<=x<q for x in shift)
    a=live=0
    for h,w in assignments(F,grid,weights,n-b):
        C0=constants(P,h,F)
        C=[F.sub(x,y) for x,y in zip(C0,shift)]
        if C.count(0)>2*b:
            if audit:assert coefficient_dp(C,P,h,F,b)==0
            continue
        live+=1
        z=coefficient_uni(C,P,h,F,grid,weights,b)
        if audit:assert z==coefficient_dp(C,P,h,F,b)
        a=F.add[a][F.mul[z][w]]
    if bound is not None:assert live==bound
    assert q!=4 or a in (0,1)
    return a,(live,tuple(shift),tuple(trace))

def exact_bases():
    for q,j in BETAS.items():
        d,L=DEN,BOUNDS[q];a=2*j
        assert a*q<d
        assert 3**(d-j)*1000**d < L**d
        assert 3**d*d**d*(q-1)**(d-a)*1000**d < L**d*q**d*a**a*(d-a)**(d-a)
    return dict(BOUNDS)
