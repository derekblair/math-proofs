#!/usr/bin/env python3
"""Independent finite guard/weight and adaptive-path control. No native crypto."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb

GF=range(4)
def mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return c
def ev(P,x):
    r=0
    for c in P[::-1]:r=mul(r,x)^c
    return r
def code(P,n):return tuple(ev(P,i)for i in range(n))
def S(n,r):return tuple(frozenset(a)for a in combinations(range(n),r))
def xor(a,b):return tuple(x^y for x,y in zip(a,b))

def run():
    n,f,h=4,1,2
    B=((0,1,2,3),(3,2,1,0))
    polys={}
    known={}
    for j,t in enumerate((3,4)):
        a=t if j==0 else h
        polys[j]={}
        known[j]={}
        for P in product(GF,repeat=t):
            C=code(P,n)
            polys[j][(C[:a],P[h:] if j else ())]=P
            known[j][C[:t]]=P[h:]
        assert len(polys[j])==4**t
    states=path_count=guard_terms=hist_paths=0
    vals={}
    for r in range(n-h+1):
      for I in S(n,r):
        ids=sorted(I)
        ff=[Counter(),Counter()]
        scored=Counter()
        total=0
        for fresh in product(GF,repeat=2*r):
            XX=[list(a)for a in B]
            for a,j in enumerate(ids):
                XX[0][j]=fresh[2*a];XX[1][j]=fresh[2*a+1]
            X0,X1=map(tuple,XX)
            for ext in product(GF,repeat=2):
                P0=polys[0][(X0[:3],())]
                P1=polys[1][(X1[:2],ext)]
                w0=xor(code(P0,n)[3:],X0[3:])
                w1=xor(code(P1,n)[2:],X1[2:])
                W=w0+w1
                keys=(P0[h:],ext)
                state=sum(W)
                # This arbitrary fixed toy caller chooses its test tier and
                # optional first capture from public/previous visible data.
                j=(W[0]^W[-1])&1
                maybe_pre=(state+W[0])%4 if state%3==0 else None
                def seen(k):
                    return ()if k is None else (k,B[0][k],B[1][k],X0[k],X1[k])
                pre=seen(maybe_pre)
                # Score using a literal fixed-table decoder, independent of
                # the hidden mixing subset and the hypothetical test bit.
                Wj=(0,)*(3 if j==0 else 2)+(w0 if j==0 else w1)
                predicted=known[j][xor(B[j],Wj)[:(3+j)]]
                states+=1
                for U in product(GF,repeat=2):
                  for beta in (0,1):
                    Z=keys[j]if beta==0 else U[:len(keys[j])]
                    sibling=keys[1-j]
                    k=(sum(Z)+sum(sibling)+W[-1])%4
                    maybe_post=k if maybe_pre is None and (sum(Z)+state)%2 else None
                    post=seen(maybe_post)
                    lab=maybe_pre if maybe_pre is not None else (maybe_post if maybe_post is not None else 0)
                    C=frozenset([lab])
                    g=int(Z!=predicted)
                    trace=(W,j,pre,Z,sibling,post,lab,g)
                    total+=1;path_count+=1
                    scored[C]+=1 if g==beta else -1
                    if r==n-h and not C&I:ff[beta][trace]+=1
        vals[I]=({C:F(y,2*total)for C,y in scored.items()},total)
        if r==n-h:
            assert ff[0]==ff[1]
            hist_paths+=len(ff[0])
    D=[]
    for r in range(n-h+1):
        DD=sum(y for I in S(n,r)for C,y in vals[I][0].items()if not C&I)/len(S(n,r))
        D.append(DD)
    assert D[0]!=0 and D[-1]==0
    combined=0
    for r in range(n-h):
        before=after=F(0)
        for I in S(n,r):
          for i in range(n):
            if i in I:continue
            J=I|{i}
            before+=sum(y for C,y in vals[I][0].items()if not C&J)
            after+=sum(y for C,y in vals[J][0].items()if not C&J)
            guard_terms+=1
        denom=len(S(n,r))*(n-r)
        before/=denom;after/=denom
        assert before==D[r]*F(n-r-f,n-r)
        assert after==D[r+1]
        combined+=(before-after)*F(comb(n,f),comb(n-r-1,f))
    assert combined==D[0]
    print(states,'toy setup states;',path_count,'test paths;',
          hist_paths,'terminal distinct allowed transcripts;',guard_terms,'averaged edges;',
          'exact biases',tuple(map(str,D)),flush=True)

    # Independently compare the finite reciprocal sum, telescoping formula,
    # and product of guard probabilities for a range of parameters.
    rows=0
    for n in range(2,33):
      for f in range(n):
       for h in range(f,n):
        k=n-h
        v=sum((F(comb(n,f),comb(s,f))for s in range(h,n)),F(0))
        if f==0:z=F(k)
        elif f==1:z=n*sum((F(1,s)for s in range(h,n)),F(0))
        else:z=F(f*comb(n,f),f-1)*(F(1,comb(h-1,f-1))-F(1,comb(n-1,f-1)))
        assert v==z
        p=F(1)
        for r in range(k):p*=F(n-r-f,n-r)
        assert p==F(comb(h,f),comb(n,f))
        rows+=1
    print(rows,'exact weight and guard parameter cases',flush=True)

if __name__=='__main__':run()
