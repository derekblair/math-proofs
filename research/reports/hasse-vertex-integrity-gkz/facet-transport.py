#!/usr/bin/env python3
"""Explicit facet-Euler moment transport with a checked symbol-rank window."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from functools import lru_cache
from importlib import import_module
from math import lcm,gcd,prod

g=import_module("moments")
rf=import_module("row-polynomial-pencils")
ff=import_module("matrix-factorial")
stable=import_module("stable-fast-fibre")
raw=import_module("one-point-transport")
sat=import_module("saturation")


def det(A):
    n=len(A)
    return sum((-1)**sum(pi[i]>pi[j] for i in range(n) for j in range(i+1,n))*
               prod(A[i][pi[i]] for i in range(n))
               for pi in permutations(range(n)))


def ev(a,b):return sum(x*y for x,y in zip(a,b))


def facets(A):
    d=len(A[0]);f=set()
    for C in combinations(A,d-1):
        v=tuple((-1)**i*det([row[:i]+row[i+1:] for row in C]) for i in range(d))
        if not any(v):continue
        test=[ev(v,a) for a in A]
        if min(test)<0<max(test):continue
        if max(test)<=0:
            v=tuple(-x for x in v)
            test=[-t for t in test]
        q=gcd(*test)
        if q:f.add(tuple(Q(x,q) for x in v))
    return tuple(sorted(f))


def columns_through(A,h,r):
    S=[set() for _ in range(r+1)]
    S[0].add((0,)*len(A[0]))
    for i in range(r+1):
        for a,k in zip(A,h):
            if i+k<=r:
                S[i+k].update(g.plus(a,b) for b in S[i])
    return [tuple(sorted(B)) for B in S]


def choose_rows(M,p,n):
    pivot={}
    selected=[]
    for i,row in enumerate(M):
        v=[x%p for x in row]
        for j in range(n):
            k=v[j]
            if not k:continue
            if j not in pivot:
                u=pow(k,-1,p)
                pivot[j]=[t*u%p for t in v]
                selected.append(i)
                break
            v=[(a-k*b)%p for a,b in zip(v,pivot[j])]
        if len(selected)==n:return selected
    raise stable.Unstable("symbol window does not span a needed height modulo p")


def inv(A):
    n=len(A)
    M=[[Q(a) for a in r]+[Q(int(i==j)) for j in range(n)]
       for i,r in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if M[i][j])
        M[j],M[k]=M[k],M[j]
        h=M[j][j]
        M[j]=[u/h for u in M[j]]
        for i in range(n):
            if i!=j and M[i][j]:
                h=M[i][j]
                M[i]=[u-h*v for u,v in zip(M[i],M[j])]
    return [row[n:] for row in M]


def add_forms(total,block,coeff):
    for j,v in block.items():
        u=total.get(j,rf.F(0))+coeff*v
        if u:total[j]=u
        else:total.pop(j,None)


def integer_maps(N):
    den=(Q(1),)
    for row in N:
        for a in row:
            den=rf.mul(den,rf.quot(a.b,rf.gcd_poly(den,a.b)))
    U=[[rf.mul(x.a,rf.quot(den,x.b)) for x in row] for row in N]
    dc=lcm(*(u.denominator for w in (den,*[v for r in U for v in r]) for u in w))
    f=lambda a:tuple(int(dc*u) for u in a)
    M,D=[[f(v) for v in row] for row in U],f(den)
    k=gcd(*D,*[u for row in M for v in row for u in v])
    return [[tuple(u//k for u in v) for v in row] for row in M],tuple(u//k for u in D)


class Certificate:
    def __init__(self,model,W,p,D,*,keep_integer_weights=False):
        A=self.A=model.sat
        self.W=W=tuple(int(x) if keep_integer_weights else x%p for x in W)+(0,)*(len(A)-len(W))
        self.p=p
        self.fac=facets(A)
        self.maximum=int(max(sum(ev(F,a) for F in self.fac) for a in A))
        if any(not (0<=ev(F,a)<p) for F in self.fac for a in A):
            raise stable.Unstable("prime is at most a needed facet height")
        s=model.model
        self.ht=lambda a:int(sum(q*s.A[j][-1] for q,j in zip(s.coords(a),s.cs)))
        hs=tuple(map(self.ht,A))
        assert all(h==1 or not w for h,w in zip(hs,W))
        self.level=columns_through(A,hs,D+self.maximum)
        self.limit=D
        self.base=tuple(a for r in self.level[:D+1] for a in r)
        self.baseindex={a:j for j,a in enumerate(self.base)}
        self.lower={}
        for k in range(D+1,D+self.maximum+1):
            cols=self.level[k]
            candidates=[]; rows=[]
            for nu in self.level[k-1]:
                for i in range(len(A[0])):
                    r={}
                    for a,w in zip(A,W):
                        if w:
                            a0=g.plus(a,nu)
                            r[a0]=r.get(a0,0)+a[i]*w
                    candidates.append((nu,i))
                    rows.append([r.get(t,0) for t in cols])
            chosen=choose_rows(rows,p,len(cols)) if cols else []
            weights=inv([rows[i] for i in chosen])
            for j,v in enumerate(cols):
                self.lower[v]=tuple((candidates[t][0],candidates[t][1],q)
                                    for t,q in zip(chosen,weights[j]) if q)

    def step(self,b,j):
        A=self.A; F=self.fac; a=A[j]
        b=tuple(rf.F((u,v)) for u,v in zip(b,a))
        old=tuple(v-u for v,u in zip(b,a))
        @lru_cache(None)
        def reduce(ga):
            if ga in self.baseindex:return {self.baseindex[ga]:rf.F(1)}
            T={}
            for nu,i,c in self.lower[ga]:
                add_forms(T,reduce(nu),c*(old[i]-nu[i]))
            return T
        @lru_cache(None)
        def inverse(ga):
            rem=tuple(v-u for v,u in zip(ga,a))
            h=next((f for f in F if ev(f,rem)<0),None)
            if h is None:return reduce(rem)
            T={}
            den=ev(h,b)-ev(h,ga)
            for u,w in zip(A,self.W):
                c=ev(h,u)*w
                if c:add_forms(T,inverse(g.plus(ga,u)),rf.F(c)/den)
            return T
        out=[inverse(ga) for ga in self.base]
        return integer_maps([[T.get(j,rf.F(0)) for j in range(len(out))] for T in out])


def extract(C,model,target):
    o=stable.compressed_path(model,target)
    if o is None:return 0,0
    path,y=o
    if not path:return 1,0
    p=C.p; b=(0,)*len(y)
    ops=[]; precision=1
    for j,l in path:
        M,D=C.step(b,j)
        assert any(u%p for u in D)
        ops.append((l,M,D))
        # Case D has no positive integer zeros on admissible physical indices.
        r=sum(abs(w)*l**i for i,w in enumerate(D));v=0
        while r>=p:r//=p;v+=1
        precision+=(len(D)-1)*v
        b=tuple(u+l*v for u,v in zip(b,C.A[j]))
    assert b==y
    m=p**precision
    R=ff.identity(len(C.base));den=1
    for l,M,D in ops:
        R=ff.mat(ff.accelerated(M,1,l,m),R,m)
        den=den*ff.accelerated([[D]],1,l,m)[0][0]%m
    z=stable.vp(den,p)
    assert z<precision and R[0][0]%p**z==0
    return (R[0][0]//p**z)*pow(den//p**z,-1,p)%p,z


def replay():
    from importlib import import_module as I
    rat=I("rational-coefficients")
    tests=reject=val_losses=0
    for A,W,targets in [
         (((0,1),(1,1),(2,1)),(1,1,1),((2,4),(4,6),(7,6),(29,16))),
         (((0,0,1),(1,0,1),(0,1,1)),(1,2,3),((1,2,4),(3,4,6),(5,2,9))),
         (((0,1),(2,1),(3,1)),(1,-1,3),((1,4),(4,4),(6,6),(12,8)))]:
        M=raw.Compact(sat.Saturate(A))
        for p in (5,7,11,17,23):
            try:C=Certificate(M,W,p,2)
            except stable.Unstable:
                reject+=1
                continue
            for b in targets:
                if b[-1]>=p:continue
                val,loss=extract(C,M,b)
                expect=rat.mm(sat.literal(A,b,tuple(w%p for w in W)),p)
                assert val==expect,(A,W,b,p,val,expect)
                tests+=1
                val_losses+=bool(loss)
    degenerate=raw.Compact(sat.Saturate(((0,1),(1,1),(2,1))))
    for p in (5,7,11):
        try:Certificate(degenerate,(1,2,1),p,2)
        except stable.Unstable:reject+=1
        else:raise AssertionError("repeated-root polynomial accepted")
    assert reject and tests>=20
    print(tests,"exact facet transport fibres;",reject,"finite certificate refusals;",
          val_losses,"accepted cases with nonzero p-adic product valuation")

if __name__=="__main__":
    replay()
