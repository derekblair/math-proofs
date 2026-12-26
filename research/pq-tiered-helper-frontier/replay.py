#!/usr/bin/env python3
"""Exact ideal tiered-helper replay. No native keys, network, or deployed API."""
from collections import Counter,defaultdict
from itertools import combinations,product

Q=4
def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z
def ev(P,x):
    r=0
    for c in P[::-1]:r=mul(r,x)^c
    return r
def vec(P,n):return tuple(ev(P,x)for x in range(n))
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def sub(x,J):return tuple(x[i]for i in J)
def sets(n,f):return tuple(combinations(range(n),f))

def configs(n,t,f,claimed):
    assert 0<=f<t<=n<=Q
    anchor=f if claimed else t
    lookup={}
    for P in product(range(Q),repeat=t):
        C=vec(P,n)
        K=(C[:anchor],P[f:]if claimed else ())
        assert K not in lookup
        lookup[K]=(P,C)
    for X in product(range(Q),repeat=n):
        choices=product(range(Q),repeat=t-f)if claimed else [()]
        for request in choices:
            P,C=lookup[(X[:anchor],request)]
            W=xor(C[anchor:],X[anchor:])
            assert xor(X,(0,)*anchor+W)==C
            if claimed:assert P[f:]==request
            yield X,W,P[f:]

def literal_decode(XW,n,t,I):
    # Independent literal codeword fit, not the anchoring lookup used to encode.
    return [P for P in product(range(Q),repeat=t)if
            all(ev(P,i)==XW[i]for i in I)]

def single(n,t,f,claimed):
    C=list(configs(n,t,f,claimed))
    recovery=sets(n,t);views=sets(n,f)
    rec={I:{}for I in recovery}
    hist={F:defaultdict(Counter)for F in views}
    restored=0
    for X,W,S in C:
        a=f if claimed else t
        Y=xor(X,(0,)*a+W)
        for I in recovery:
            K=(W,sub(X,I))
            if K not in rec[I]:
                rr=literal_decode(Y,n,t,I)
                assert len(rr)==1 and rr[0][f:]==S
                rec[I][K]=S;restored+=1
            else:assert rec[I][K]==S
        for F in views:hist[F][(W,sub(X,F))][S]+=1
    hv=0;hw=n-(f if claimed else t)
    for H in hist.values():
        assert len(H)==Q**(hw+f)
        for counts in H.values():
            assert len(counts)==Q**(t-f) and len(set(counts.values()))==1
            assert sum(counts.values())*Q**(hw+f)==len(C)
            hv+=1
    return len(C),restored,hv

def mixed(claims):
    n=3;f=1;T=(2,3)
    C=[list(configs(n,t,f,j))for t,j in zip(T,claims)]
    V={F:defaultdict(Counter)for F in sets(n,f)}
    H=sum(n-(f if j else t)for t,j in zip(T,claims))
    Ssize=sum(t-f for t in T)
    for (X1,W1,S1),(X2,W2,S2) in product(*C):
        for F,tab in V.items():
            tab[(W1+W2,sub(X1,F)+sub(X2,F))][S1+S2]+=1
    K=len(C[0])*len(C[1]);branches=0
    for D in V.values():
        assert len(D)==Q**(H+2*f)
        for E in D.values():
            assert len(E)==Q**Ssize and len(set(E.values()))==1
            assert sum(E.values())*Q**(H+2*f)==K
            branches+=1
    return K,branches

def active(n,t,b,a):
    C={vec(P,n):P for P in product(range(Q),repeat=t)}
    assert len(C)==Q**t
    assert t==n-2*b-a
    reports=assignments=0
    for e in range(a+1):
      for E in sets(n,e):
        J=tuple(i for i in range(n)if i not in E)
        known={}
        for X,P in C.items():
          for k in range(b+1):
            for D in combinations(J,k):
              for vals in product(*(tuple(x for x in range(Q)if x!=X[i])for i in D)):
                R=list(X)
                for i,y in zip(D,vals):R[i]=y
                r=sub(R,J)
                assert r not in known or P==known[r]
                known[r]=P
                assignments+=1
        # Every possible toy transcript: literal distance-based admissibility.
        for r in product(range(Q),repeat=len(J)):
            M=[X for X in C if sum(X[i]!=y for i,y in zip(J,r))<=b]
            assert len(M)<=1
            assert (r in known)==bool(M)
            if M:assert C[M[0]]==known[r]
            reports+=1
    return assignments,reports

def run():
    S=[0]*3
    for n,t,f in [(3,2,1),(3,3,1),(4,2,0),(4,2,1),(4,3,1),(4,4,2)]:
        for kind in (False,True):
            a=single(n,t,f,kind);S=[x+y for x,y in zip(S,a)]
    print('single-tier setups, literal recoveries, privacy branches:',*S,flush=True)
    K=B=0
    for k in [(False,False),(True,False),(False,True)]:
        u,v=mixed(k);K+=u;B+=v
        print('mixed',k,'setup tuples',u,'exact joint privacy branches',v,flush=True)
    print('mixed total',K,B,flush=True)
    A=R=0
    for n,t,b,a in [(4,2,1,0),(4,1,1,1),(4,3,0,1),(4,4,0,0)]:
        u,v=active(n,t,b,a);A+=u;R+=v
    print('toy active source/response cases and all literal transcripts:',A,R,flush=True)

if __name__=='__main__':run()
