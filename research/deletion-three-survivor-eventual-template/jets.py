#!/usr/bin/env python3
"""Exact rational Taylor audit of the finite three-survivor residue decision."""
from fractions import Fraction as Q

ONE = (0,0,0)
T = (1,0,0)
U = (0,1,0)
Z = (0,0,1)
ZERO_LOG = (Q(0), Q(0), Q(0))  # rational constant, ln 2, ln 3

def add(p,q):
    h=dict(p)
    for i,v in q.items(): h[i]=h.get(i,Q(0))+v
    return h

def neg(p): return {i:-x for i,x in p.items()}
def sub(p,q): return add(p,neg(q))
def scalar(c): return {ONE:Q(c)}
def scale(c,p): return {i:c*v for i,v in p.items()}

def mul(p,q):
    h={}
    for i,x in p.items():
        for j,y in q.items():
            k=tuple(a+b for a,b in zip(i,j))
            if sum(k)<=2: h[k]=h.get(k,Q(0))+x*y
    return h

def prod(*ps):
    r=scalar(1)
    for p in ps: r=mul(r,p)
    return r

def inv(p):
    c=p[ONE]
    h=scale(1/c, sub(p, scalar(c)))
    return scale(1/c, add(sub(scalar(1),h),mul(h,h)))

def lscale(c,x): return tuple(c*v for v in x)
def ladd(x,y): return tuple(a+b for a,b in zip(x,y))
def jladd(p,q):
    h=dict(p)
    for i,v in q.items(): h[i]=ladd(h.get(i,ZERO_LOG),v)
    return h

def jlscale(c,p): return {i:lscale(c,v) for i,v in p.items()}
def jmul(p,q):  # real formal log coefficients times rational Taylor jet
    h={}
    for i,x in p.items():
        for j,y in q.items():
            k=tuple(a+b for a,b in zip(i,j))
            if sum(k)<=2: h[k]=ladd(h.get(k,ZERO_LOG),lscale(y,x))
    return h

def lg(q):
    N,D=q.numerator,q.denominator
    assert N>0 and D>0
    z=[Q(0)]
    for p in [2,3]:
        e=0
        while N%p==0: N//=p; e+=1
        while D%p==0: D//=p; e-=1
        z.append(Q(e))
    assert (N,D)==(1,1)
    return tuple(z)

def H(ps):
    out={}
    for p in ps:
        v=p[ONE]
        dv=sub(p,scalar(v))
        l=lg(v)
        out=jladd(out,{ONE:lscale(-v,l)})
        out=jladd(out,{i:lscale(-s,ladd((Q(1),Q(0),Q(0)),l)) for i,s in dv.items()})
        out=jladd(out,{i:(-s/(2*v),Q(0),Q(0)) for i,s in mul(dv,dv).items()})
    return out

def partial_sum(ps):
    s=scalar(0)
    for p in ps: s=add(s,p)
    return s

def polynomials(sig):
    t={T:Q(1)}
    z={Z:Q(1)}
    # n parity sigma means j_balanced/n=(1-sigma*t)/2.
    q_bal=add(scalar(Q(1,2)),scale(Q(-sig,2),t))
    q=add(scalar(Q(1,3)),{U:Q(1)})
    d=inv(prod(sub(scalar(1),t),sub(scalar(1),scale(2,t))))
    def countPure(x): return prod(x,sub(x,t),sub(x,scale(2,t)),d)
    l_bal=sub(scalar(1),q_bal)
    p_bal=[countPure(l_bal),
           scale(3,prod(q_bal,l_bal,sub(l_bal,t),d)),
           scale(3,prod(l_bal,q_bal,sub(q_bal,t),d)),
           countPure(q_bal)]
    R=jmul(H(p_bal),inv(partial_sum(p_bal[1:3])))
    l=sub(scalar(1),q)
    a=add(scale(Q(1,2),l),z)
    c=sub(scale(Q(1,2),l),z)
    p=[countPure(l),
       scale(3,prod(q,a,sub(a,t),d)),
       scale(6,prod(a,q,c,d)),
       scale(3,prod(a,q,sub(q,t),d)),
       scale(3,prod(q,c,sub(c,t),d)),
       scale(3,prod(c,q,sub(q,t),d)),
       countPure(q)]
    S=partial_sum(p[1:-1])
    L=jmul(jladd(H(p),jlscale(-1,jmul(R,S))),inv(p[2]))
    return R,L

b=(Q(-45,8),Q(-36),Q(243,8))
c=(Q(-243,8),Q(-81),Q(729,8))
assert ladd(lscale(Q(1,3),c),lscale(-1,b))==(Q(-9,2),Q(9),Q(0))
# b>= (243/8)(13/12) -36(3/4) -45/8 > 0 by simple strict log enclosures.
assert (Q(243,8)*Q(13,12)-36*Q(3,4)-Q(45,8))>0
for sig in (0,1):
    R,L=polynomials(sig)
    assert R[ONE]==(0,4,-1) and R[T]==(0,-4,0)
    assert L[ONE]==(0,-17,Q(27,2))
    for i in [U,Z,(1,1,0),(1,0,1),(0,1,1)]: assert L.get(i,ZERO_LOG)==ZERO_LOG
    assert L[(0,2,0)]==c
    assert lscale(Q(1,4),L[(0,0,2)])==b
    print("parity",sig,"L_tq=0; c=",c,"b=",b)
