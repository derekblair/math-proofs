#!/usr/bin/env python3
"""Exact lifted algebraic coefficients over a presented finite extension."""
from fractions import Fraction as Q
from functools import lru_cache
from importlib import import_module
from itertools import count, product
from math import factorial, lcm, comb
from collections import defaultdict
import random

g=import_module("moments")
sat=import_module("saturation")
one=import_module("one-point-transport")
balanced=import_module("balanced-transport")
rat=import_module("rational-coefficients")


class Field:
    """Power-basis arithmetic over Q or F_p with monic defining polynomial."""
    def __init__(self,G,p=None):
        self.G=tuple(G)
        self.s=len(G)
        self.p=p

    def reduce(self,a):
        if self.p is None:
            return Q(a)
        return rat.mm(Q(a),self.p)

    def __call__(self,x):
        if isinstance(x,Element):
            assert x.field is self
            return x
        if not isinstance(x,(list,tuple)):
            x=(x,)
        assert len(x)<=self.s
        return Element(self,tuple(self.reduce(z) for z in x)+(self.reduce(0),)*(self.s-len(x)))

    def mult(self,a,b):
        s=self.s
        c=[0]*(2*s-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:c[i+j]+=x*y
        for i in range(2*s-2,s-1,-1):
            if c[i]:
                for j,x in enumerate(self.G):
                    c[i-s+j]-=c[i]*x
        return self(c[:s])

    @lru_cache(maxsize=1024)
    def inverse(self,a):
        if self.p:
            return a**(self.p**self.s-2)
        n=self.s
        muls=[(a*self((0,)*i+(1,))).a for i in range(n)]
        rows=[[muls[j][i] for j in range(n)]+[Q(int(i==0))] for i in range(n)]
        for j in range(n):
            i=next(i for i in range(j,n) if rows[i][j])
            rows[i],rows[j]=rows[j],rows[i]
            v=rows[j][j]
            rows[j]=[a/v for a in rows[j]]
            for i in range(n):
                if i!=j and rows[i][j]:
                    v=rows[i][j]
                    rows[i]=[x-v*y for x,y in zip(rows[i],rows[j])]
        return self([row[-1] for row in rows])


class Element:
    def __init__(self,F,a):
        self.field,self.a=F,a

    def __bool__(self):return any(self.a)
    def __hash__(self):return hash((id(self.field),self.a))

    def __eq__(self,v):
        return self.a==self.field(v).a

    def __add__(self,v):
        F=self.field
        return F(tuple(x+y for x,y in zip(self.a,F(v).a)))

    __radd__=__add__

    def __neg__(self):return self.field(tuple(-a for a in self.a))
    def __sub__(self,v):return self+-self.field(v)
    def __rsub__(self,v):return self.field(v)+-self

    def __mul__(self,v):
        F=self.field
        return F.mult(self.a,F(v).a)

    __rmul__=__mul__

    def __truediv__(self,v):
        f=self.field; v=f(v)
        if not v:raise ZeroDivisionError
        return self*f.inverse(v)

    def __rtruediv__(self,v):return self.field(v)/self

    def __pow__(self,n):
        if n<0:return self.field.inverse(self)**(-n)
        x=self.field(1); y=self
        while n:
            if n&1:x=x*y
            n//=2
            if n:y=y*y
        return x


class Lift:
    def __init__(self,p,G):
        self.p=p
        self.F=Field(tuple(g%p for g in G),p)
        self.K=Field(tuple(g%p for g in G))
        self.k=len(G)

    def lower(self,v):
        """Reduce an element with p-unit rational coefficients."""
        return self.F(v.a)

    def raise_(self,v):
        return self.K(self.F(v).a)

    def step(self,T,b,j,x):
        rows=[]
        for h,col,next_cols in T.euler:
            for i,v in enumerate(b):
                row={col:h[i]-v}
                for k,nc in enumerate(next_cols):
                    row[nc]=row.get(nc,0)+T.A[k][i]*x[k]
                rows.append((row,None))
        rows.extend(({T.U[g.plus(h,T.A[j])]:1},i) for i,h in enumerate(T.read))
        M=balanced.symbolic(rows,len(T.vars),T.anchors,len(T.read),self.K)
        d=lcm(*(c.denominator for row in M for a in row for c in a.a))
        return tuple(tuple(d*a for a in row) for row in M),d

    def apply(self,T,path,x):
        if not path:return self.K(1)
        b=T.zero; matrices=[]
        for j in path:
            b=g.plus(b,T.A[j])
            matrices.append(self.step(T,b,j,x))
        while len(matrices)>1:
            matrices=[balanced.times(matrices[i+1],matrices[i]) if i+1<len(matrices)
                      else matrices[i] for i in range(0,len(matrices),2)]
        M,d=matrices[0]
        z=T.read.index(T.zero)
        return self.K([a/d for a in M[z][z].a])

    def residue(self,model,b,weights,*,force_perturbation=False):
        assert all(a[-1]==1 for a in model.A) and 0<=b[-1]<self.p
        opt=model.path(b)
        if opt is None:return self.F(0)
        path,target=opt
        if not path:return self.F(1)
        B=sum(target)
        W=tuple(self.raise_(w) for w in weights)+(self.K(0),)*(len(model.sat)-len(weights))
        for D in count(1):
            T=g.Transport(model.sat,D)
            if not force_perturbation:
                try:return self.lower(self.apply(T,path,W))
                except g.Unforced:pass
            A=T.A;H=len(T.vars);Gamma=max(max(x) for x in T.vars)
            mass=max(sum(a[i] for a in A) for i in range(len(A[0])))
            U=1+Gamma+B+mass*(1+self.k*(self.p-1))
            CG=(1+self.k*self.p)**self.k
            t=self.p*(factorial(H)*(U*CG)**H+2)
            x=tuple(a+t**((H+1)**j) for j,a in enumerate(W))
            try:return self.lower(self.apply(T,path,x))
            except g.Unforced:continue


class Power:
    def __init__(self,H,field,backend="selected"):
        self.field=field
        self.trans=tuple(H); self.W=tuple(field.F(H[a]) for a in H)
        self.A=tuple(a+(1,) for a in H)
        self.model=one.Compact(sat.Saturate(self.A)) if backend=="selected" else None
        self.cache={}
        if self.model is None:
            exp0=(0,)*len(self.trans[0])
            poly={exp0:field.F(1)}
            for _ in range(field.p-1):
                poly=poly_mul(poly,H,field)
            self.dense=poly

    def coeff(self,b):
        if min(b,default=0)<0:return self.field.F(0)
        if self.model is None:return self.dense.get(b,self.field.F(0))
        if b not in self.cache:
            self.cache[b]=-self.field.residue(self.model,b+(self.field.p-1,),self.W)
        return self.cache[b]


def poly_mul(A,B,field,rho=None):
    F=field.F
    o=defaultdict(lambda:F(0))
    for a,x in A.items():
        for b,y in B.items():
            z=tuple(i+j for i,j in zip(a,b))
            if rho is None or all(i<=j for i,j in zip(z,rho)):
                o[z]+=x*y
    return {a:v for a,v in o.items() if v}


def in_branch(E,jet,field,rho):
    F=field.F
    power={(0,)*len(rho):F(1)}
    out=defaultdict(lambda:F(0))
    d=max((a[-1] for a in E),default=0)
    for j in range(d+1):
        block={a[:-1]:w for a,w in E.items() if a[-1]==j}
        for a,v in poly_mul(block,power,field,rho).items():out[a]+=v
        if j<d:power=poly_mul(power,jet,field,rho)
    return {a:v for a,v in out.items() if v}


def selected_abc(E,jet,rho,b,field,backend="selected"):
    p=field.p; F=field.F; n=len(b)
    E={a:F(w) for a,w in E.items() if F(w)}
    E_y={a[:-1]+(a[-1]-1,):w*a[-1] for a,w in E.items() if a[-1] and w*a[-1]}
    check=in_branch(E_y,jet,field,rho)
    if set(check)!={rho}:raise ValueError("invalid derivative-minimal box")
    beta=check[rho]
    P={a:w*a[-1] for a,w in E.items() if a[-1] and w*a[-1]}
    power=Power(E,field,backend)
    dims=[max(a[j] for a in E) for j in range(n+1)]
    B=tuple(product(*(range(i+1) for i in dims)))
    digits_used=0
    while P and any(b):
        digits=tuple(v%p for v in b)+(p-1,)
        U={}
        for a in B:
            idx=tuple(p*v+w for v,w in zip(a,digits))
            w=sum((v*power.coeff(tuple(i-j for i,j in zip(idx,z))) for z,v in P.items()),F(0))
            if w:U[a]=w**(p**(field.k-1))
        P=U
        b=tuple(v//p for v in b)
        digits_used+=1
    alpha=in_branch(P,jet,field,rho).get(rho,F(0))
    return (alpha/beta)**(p**(digits_used%field.k))


def replay():
    tests=0
    for p,G in ((2,(1,1)),(3,(1,0)),(5,(2,0))):
        field=Lift(p,G)
        F=field.F
        a=F((0,1))
        assert a**p!=a and a**(p**field.k)==a
        model=one.Compact(sat.Saturate(((0,1),(1,1))))
        for j in range(p):
            v=field.residue(model,(j,p-1),(a,a+1),force_perturbation=True)
            want=a**(p-1-j)*(a+1)**j/F(factorial(j)*factorial(p-1-j))
            assert v==want
            tests+=1
        # f=a*x+f², so f_n=C_(n-1)*a^n, with a genuinely nonprime.
        E={(0,1):F(1),(1,0):-a,(0,2):F(-1)}
        for n in (1,2,3,4,7,13,26,55):
            want=F(comb(2*(n-1),n-1)//n)*a**n
            assert selected_abc(E,{},(0,),(n,),field,backend="dense")==want
            tests+=1
        assert selected_abc({(0,1):F(1),(1,0):-a},{},(0,),(1,),field)==a
        assert selected_abc(E,{},(0,),(4,),field)==F(5)*a**4
    field=Lift(3,(1,0))
    F=field.F; a=F((0,1))
    base={(2,0):F(1),(1,1):F(2),(0,2):F(1)}
    r=poly_mul(base,{(0,0):F(1),(1,0):a,(0,1):-a},field)
    E={v+(0,):-w for v,w in r.items()}
    E[(0,0,2)]=F(1)
    chart=import_module("singular-algebraic")
    _,_,known=chart.fixture(-1,1,1)
    for b in ((1,0),(1,1),(1,2),(1,3),(2,3),(3,3),(3,4)):
        actual=selected_abc(E,{(1,0):F(1)},(1,0),b,field,backend="dense")
        assert actual==F(known(b))*a**(sum(b)-1)
        tests+=1
    print(tests,"extension-field comparisons, including singular bivariate fixtures;",
          "forced one-point fibres in F4/F9/F25 and six selected ABC computations")

if __name__=="__main__":
    replay()
