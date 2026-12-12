#!/usr/bin/env python3
"""Certified square-root fast path when repeated-column pencils have good content."""
from collections import Counter
from importlib import import_module
from math import factorial
from fractions import Fraction as Q

g=import_module("moments")
bl=import_module("balanced-transport")
one=import_module("one-point-transport")
sat=import_module("saturation")
rat=import_module("rational-coefficients")
rf=import_module("row-polynomial-pencils")
ff=import_module("matrix-factorial")


class Unstable(Exception):
    pass


def vp(z,p):
    if not z:raise ArithmeticError("exactly zero integer has no finite valuation")
    u=0
    while z%p==0:
        u+=1;z//=p
    return u


def root_indices(polys,L):
    S=set()
    for w in polys:
        assert w
        for a,b,v in rf.ranges(w,1,L):
            if not v:S.update(range(a,b+1))
    return sorted(S)


def blockdata(T,b,j,L,x,p):
    N,D,polys=rf.pencil(T,b,j,x)
    exceptions=root_indices((*polys,D),L)
    if len(exceptions)<L and not any(v%p for v in D):
        raise Unstable("the generic denominator has prime content in this block")
    M=[]
    cur=1
    lost=0
    for z in exceptions+[L+1]:
        if cur<z:M.append(("long",cur,z-cur,N,D))
        if z<=L:
            mat,d=bl.step(T,tuple(a+z*v for a,v in zip(b,T.A[j])),j,x)
            lost+=vp(d,p)
            M.append(("point",mat,d))
        cur=z+1
    if len(exceptions)<L:
        bound=sum(abs(w)*L**i for i,w in enumerate(D))
        v=0
        while bound>=p:
            v+=1;bound//=p
        # The lifted path height is <p; each residue root is visited once.
        lost+=(len(D)-1)*v
    return M,lost


def compressed_path(model,b):
    """The saturation cone/lattice construction without writing a word of length p."""
    S=model.model  # model is Compact(Saturate(A))
    y=tuple(b[i] for i in S.rs)
    coords=S.coords(y)
    if any(sum(S.A[j][i]*c for j,c in zip(S.cs,coords))!=b[i]
           for i in range(len(b))):
        return None
    if S.sig(y) not in S.residues:return None
    B=S.conic(y)
    if B is None:return None
    J,z=B
    C=tuple(x.numerator//x.denominator for x in z)
    rem=tuple(v-sum(S.proj[j][i]*c for j,c in zip(J,C)) for i,v in enumerate(y))
    M=Counter()
    for j,c in zip(J,C):
        for k in model.old_indices[j]:M[k]+=c
    if any(rem):
        M.update(model.old_indices[S.k[rem]])
    return tuple(sorted((j,c) for j,c in M.items() if c)),y


def attempt(model,b,W,p,*,try_depth=1,force_perturbation=False):
    assert all(a[-1]==1 for a in model.A) and 0<=b[-1]<p
    o=compressed_path(model,b)
    if o is None:return 0,0,0
    blocks,target=o
    if not blocks:return 1,0,0
    W=tuple(int(a)%p for a in W)+(0,)*(len(model.sat)-len(W))
    T=g.Transport(model.sat,try_depth)
    x=one.specialization(T,W,sum(target),p)[0] if force_perturbation else W
    beta=T.zero
    operations=[]; v_bound=0; exceptions=0
    for j,L in blocks:
        try:op,loss=blockdata(T,beta,j,L,x,p)
        except g.Unforced as e:
            raise Unstable(str(e)) from e
        operations+=op
        exceptions+=sum(o[0]=="point" for o in op)
        v_bound+=loss
        beta=tuple(a+L*v for a,v in zip(beta,T.A[j]))
    assert beta==target and sum(L for _,L in blocks)<p
    q=p**(v_bound+1)
    num=ff.identity(len(T.read));den=1
    for op in operations:
        if op[0]=="point":
            _,M,d=op
        else:
            _,s,L,N,D=op
            M=ff.accelerated(N,s,L,q)
            d=ff.accelerated([[D]],s,L,q)[0][0]
        num=ff.mat(M,num,q);den=den*d%q
    v=vp(den,p)
    assert v<=v_bound
    loc=T.read.index(T.zero)
    # The saturated target has height <p and integer weights, so the
    # exact reduced answer is p-integral even if this expression isn't reduced.
    u=num[loc][loc]
    assert u%p**v==0
    return (u//p**v)*pow(den//p**v,-1,p)%p,exceptions,v


def choose_backend(model,b,W,p,depth=1):
    try:
        return attempt(model,b,W,p,try_depth=depth,force_perturbation=True)[0],"certified-fast"
    except Unstable:
        return one.residue(model,b,W,p),"one-point-fallback"


def replay():
    A=((0,1),(1,1))
    U=one.Compact(sat.Saturate(A))
    tested=0; ex=0
    for p in (13,31,61):
        q,A0,loss=attempt(U,(p//3,p-1),(2,3),p)
        r=one.residue(U,(p//3,p-1),(2,3),p)
        assert q==r
        tested+=1;ex+=A0
    T0=one.Compact(sat.Saturate(((0,0,1),(1,0,1),(0,1,1))))
    b=(3,4,16)
    v=attempt(T0,b,(1,2,-1),17)
    assert v[0]==one.residue(T0,b,(1,2,-1),17)
    a=attempt(U,(0,10),(2,0),13,force_perturbation=True)
    assert a[0]==rat.mm(sat.literal(A,(0,10),(2,0)),13)
    # At zero target weight this accepted pencil really loses two
    # powers of p in the *expanded* product; unit-only evaluation fails.
    with_loss=attempt(U,(2,6),(0,1),7,force_perturbation=True)
    assert with_loss[2]==2 and with_loss[0]==0
    # The reduced state test has a stable total-degree diagonal and
    # runs signed precision arithmetic under two independent poles.
    p=17; x=9
    T=g.Transport(A,1)
    N,D,W=rf.pencil(T,(0,0),0,(x,4))
    zeros=0
    for i in range(1,11):
        if any(not rf.exact_horner(z,i) for z in (*W,D)):zeros+=1
    assert zeros==len(root_indices((*W,D),10))
    print(tested+3,"full stable-fibre comparisons,",ex+a[1]+v[1]+with_loss[1],
          "isolated numerical repairs, one with p-adic loss two, and independent root-set replay")

if __name__=="__main__":
    replay()
