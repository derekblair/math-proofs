#!/usr/bin/env python3
"""Factor forced moment shifts into small rational matrices, then binary split."""
from fractions import Fraction as Q
from importlib import import_module
from math import lcm, factorial
from itertools import count

g=import_module("moments")


def symbolic(rows,N,anchors,count,cast=Q):
    """Linear rather than numeric RHS. Dependent rows are redundant on
    the old-derivative vectors that truly arise, and are not used."""
    piv={}
    for a,right in rows:
        v={j:cast(c) for j,c in a.items() if c}
        rhs=[cast(int(right is not None and i==right)) for i in range(count)]
        while v:
            j=min(v)
            if j not in piv:
                co=v[j]
                piv[j]=({l:c/co for l,c in v.items()},[x/co for x in rhs])
                break
            row,old=piv[j]
            co=v[j]
            rhs=[x-co*y for x,y in zip(rhs,old)]
            for l,c in row.items():
                x=v.get(l,0)-co*c
                if x:v[l]=x
                else:v.pop(l,None)
    # Expand all numeric/free-variable dependencies symbolically.
    forms={}
    for j in reversed(range(N)):
        if j not in piv:
            forms[j]=([cast(0)]*count,{j:cast(1)})
            continue
        row,rhs=piv[j]
        free={}
        for l,co in row.items():
            if j==l:continue
            known,v=forms[l]
            rhs=[x-co*y for x,y in zip(rhs,known)]
            for k,c in v.items():
                x=free.get(k,0)-co*c
                if x:free[k]=x
                else:free.pop(k,None)
        forms[j]=(rhs,free)
    if any(forms[j][1] for j in anchors):
        raise g.Unforced("not enough forced derivative rows over the chosen weight point")
    return [forms[j][0] for j in anchors]


def step(T,b,j,x):
    rows=[]
    for h,col,next_cols in T.euler:
        for i,v in enumerate(b):
            row={col:h[i]-v}
            for k,next_col in enumerate(next_cols):
                row[next_col]=row.get(next_col,0)+T.A[k][i]*x[k]
            rows.append((row,None))
    rows.extend(({T.U[g.plus(h,T.A[j])]:1},i) for i,h in enumerate(T.read))
    M=symbolic(rows,len(T.vars),T.anchors,len(T.read))
    den=lcm(*(v.denominator for row in M for v in row))
    return tuple(tuple((den*v).numerator for v in row) for row in M),den


def times(a,b):
    A,u=a; B,v=b
    C=tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)
    return C,u*v


def apply(T,path,x):
    if not path:
        return Q(1)
    b=T.zero
    matrices=[]
    for j in path:
        b=g.plus(b,T.A[j])
        matrices.append(step(T,b,j,x))
    while len(matrices)>1:
        matrices=[times(matrices[i+1],matrices[i]) if i+1<len(matrices) else matrices[i]
                  for i in range(0,len(matrices),2)]
    M,d=matrices[0]
    z=T.read.index(T.zero)
    return Q(M[z][z],d)


def binary_product(xs):
    xs=list(xs)
    while len(xs)>1:
        xs=[xs[i]*xs[i+1] if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
    return xs[0] if xs else 1


def at_zero(samples,B,K):
    scale=factorial(B)
    common=factorial(K)**2
    top=binary_product(-s for s,_ in samples)
    num=0
    for t,v in samples:
        y=v*scale
        assert y.denominator==1
        den=binary_product(t-s for s,_ in samples if t!=s)
        assert common%den==0 and top%t==0
        num+=y.numerator*(top//(-t))*(common//den)
    return Q(num,scale*common)


def value(model,b,weights):
    """Exact saturation, binary splitting and common-denominator interpolation.

    The target weights are integers. A parameter-dependent symbolic rank bound
    and the same finite integer pole avoidance as in the base transport imply
    that the depth loop terminates.
    """
    opts=model.path(b)
    if opts is None:return Q(0)
    path,target=opts
    if not path:return Q(1)
    B=sum(target)
    W=tuple(weights)+(0,)*(len(model.sat)-len(weights))
    for D in count(1):
        T=g.Transport(model.sat,D)
        try:return apply(T,path,W)
        except g.Unforced:pass
        H=len(T.vars)
        e=[(H+1)**i for i in range(len(W))]
        need=B*e[-1]+1
        K=need+len(path)*H*e[-1]
        samples=[]
        for t in range(1,K+1):
            try:y=apply(T,path,[a+t**f for a,f in zip(W,e)])
            except g.Unforced:continue
            samples.append((t,y))
            if len(samples)==need:return at_zero(samples,B,K)


def replay():
    tests=0; failures=0
    for A in [((0,1),(1,1),(2,1)),((0,1),(1,1)),((1,0),(0,1),(1,1))]:
        T=g.Transport(A,1)
        for weights in [(1,2,3),(0,1,-1),(1,1,1),(0,0,0)]:
            weights=weights[:len(A)]
            for path in [(0,1),(0,1,0),(1,),(1,0,1,1)]:
                try:
                    a=T.at(path,weights)
                except g.Unforced:
                    try:apply(T,path,weights)
                    except g.Unforced:
                        failures+=1
                        continue
                    raise AssertionError("different forcing")
                b=apply(T,path,weights)
                assert a==b,(A,weights,path,a,b)
                tests+=1
    assert tests==48
    # The two routines must also refuse genuinely underdetermined reads.
    for f in (lambda:g.forcing([({0:1,1:1},0)],2,[0]),
              lambda:symbolic([({0:1,1:1},None)],2,[0],1)):
        try:f()
        except g.Unforced:continue
        raise AssertionError("unforced read was incorrectly accepted")
    xs=[(t,Q(t*t+3*t-2,6)) for t in (2,3,7)]
    assert at_zero(xs,3,7)==Q(-1,3)
    N=import_module("saturation").Saturate(((0,1),(2,1),(3,1)))
    assert value(N,(1,2),(1,-1,-1))==0
    print(tests,"exact matrix-transport matches; paired refusal, common-denominator interpolation and one saturation hole")

if __name__=="__main__":
    replay()
