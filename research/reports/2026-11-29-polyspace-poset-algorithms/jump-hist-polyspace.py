from itertools import permutations
from functools import cache
from collections import defaultdict
from math import comb, factorial
from random import Random

def bp(S):
    while S:
        x=S&-S;yield x;S^=x

SAT=-1; TAG=-2; EMPTY=0
# Exact small helper. Actual last core or chosen distinguished satellite is visible.
def F(P,Q,A,z=0):
    q=Q.bit_count();out=defaultdict(int)
    if q<=1:
        # polynomial symmetry base, no branching over actual unmarked labels
        dep=sum(bool(P[x.bit_length()-1]&Q) for x in bp(A&~z))
        free=(A&~z).bit_count()-dep
        dp={(0,0,0,0,EMPTY,EMPTY,0):1}
        for size in range(1+q+A.bit_count()):
            nex=defaultdict(int)
            for (a,b,c,w,f,l,t),v in dp.items():
                if w==q:out[a+b+c,c,f,l,t]+=v
                if w<q:
                    e=Q.bit_length()
                    nex[a,b,c,1,f or e,e,t]+=v
                if a<free:nex[a+1,b,c,w,f or SAT,SAT,t]+=v*(free-a)
                if b<dep and w:nex[a,b+1,c,w,f or SAT,SAT,t+int(l>0)]+=v*(dep-b)
                if A&z and not c:
                    dependent=bool(P[z.bit_length()-1]&Q)
                    if w or not dependent:nex[a,b,1,w,f or SAT,TAG,t+int(l>0 and dependent)]+=v
            dp=nex
        return out
    L=Q;half=q//2
    while L:
        R=Q^L
        if L.bit_count()==half and all(not(P[x.bit_length()-1]&R) for x in bp(L)):
            E=sum(x for x in bp(A) if not(P[x.bit_length()-1]&R))
            B=A^E
            U=F(P,L,E,z);V=F(P,R,B,z)
            for (i,c1,f1,l1,t1),v1 in U.items():
                avail_tag=int(bool(E&z) and not c1)
                avail=E.bit_count()-i-avail_tag
                for (r,c2,f2,l2,t2),v2 in V.items():
                    assert f2>0 and not(c1 and c2)
                    d0=int(l1>0 and bool(P[f2-1]>>(l1-1)&1))
                    out[i+r,c1+c2,f1,l2,t1+t2+d0]+=v1*v2
                    length=R.bit_count()+r
                    for newtag in range(avail_tag+1):
                      for a in range(avail+1):
                        j=a+newtag
                        if not j:continue
                        base=v1*v2*comb(avail,a)
                        for d in range(t2+1):
                         for e in range(length-t2):
                          for trailing in [0,1]:
                           occupied=d+e+trailing
                           if occupied==0 or occupied>j:continue
                           ways=base*comb(t2,d)*comb(length-1-t2,e)*comb(j-1,occupied-1)
                           end=l2 if not trailing else SAT
                           nt=t1+t2+d0-d
                           tagged_last=factorial(j-1) if trailing and newtag else 0
                           out[i+r+j,c1+c2+newtag,f1,end,nt]+=ways*(factorial(j)-tagged_last)
                           if tagged_last:out[i+r+j,c1+c2+newtag,f1,TAG,nt]+=ways*tagged_last
        L=(L-1)&Q
    return {key:v for key,v in out.items() if v}

def literal(P,Q,A,z):
    out=defaultdict(int); S=A
    while True:
        for p in permutations(x.bit_length() for x in bp(Q|S)):
            seen=0;t=0;l=0
            for x in p:
                if P[x-1]&(Q|S)&~seen:break
                seen|=1<<(x-1)
                if l and (P[x-1]>>(l-1)&1):t+=1
                l=x
            else:
                f=p[0] if p else 0
                if f and not (Q>>(f-1)&1): f=SAT
                if l and not (Q>>(l-1)&1):l=TAG if z>>(l-1)&1 else SAT
                out[S.bit_count(),int(bool(S&z)),f,l,t]+=1
        if not S:break
        S=(S-1)&A
    return dict(out)


def reverse(P):
    return [sum(1<<j for j in range(len(P)) if P[j]>>i&1) for i in range(len(P))]

def whole(P):
    n=len(P);U=(1<<n)-1
    if n<=1:return {0:1}
    out=defaultdict(int)
    Rv=reverse(P)
    def final(A,pred):
        S=sum(x for x in bp(A) if all((pred[u.bit_length()-1]&x)==0 for u in bp(A)))
        Q=A^S
        D={}
        for z in bp(S):
            H=defaultdict(int)
            for (k,mark,f,l,t),v in F(pred,Q,S,z).items():
                if k==S.bit_count() and l==TAG:
                    assert mark
                    H[t]+=v
            D[z]=H
        return D
    L=U
    while L:
        R=U^L
        if L.bit_count()==n//2 and all(not(P[x.bit_length()-1]&R) for x in bp(L)):
            A=final(L,P);B=final(R,Rv)
            for u,H in A.items():
                for v,J in B.items():
                    b=int(bool(P[v.bit_length()-1]&u))
                    for a,x in H.items():
                        for c,y in J.items():out[a+c+b]+=x*y
        L=(L-1)&U
    return dict(out)

def hist_literal(P):
    U=(1<<len(P))-1
    H=literal(P,U,0,0);D=defaultdict(int)
    for (k,c,f,l,t),v in H.items():D[t]+=v
    return dict(D)

def close(P):
    for j in range(len(P)):
        for i in range(j):
            if P[j]>>i&1:P[j]|=P[i]
    return P

def main():
    rng=Random(696)
    checks=0
    for n in range(8):
     for _ in range(35):
        q=rng.randrange(n+1);Q=(1<<q)-1;A=((1<<n)-1)^Q
        P=[sum(1<<j for j in range(min(i,q)) if rng.randrange(2)) for i in range(n)]
        for i in range(n):
            for j in range(i):
                if P[i]>>j&1:P[i]|=P[j]
        for z in [0,*bp(A)]:
            got=F(P,Q,A,z); want=literal(P,Q,A,z)
            assert got==want,(n,P,Q,A,z,set(got.items())^set(want.items()))
            checks+=1
    print(checks,'exact whole histogram satellite calls')
    
    tests=0
    from itertools import combinations
    for n in range(6):
        es=list(combinations(range(n),2))
        for v in range(1<<len(es)):
            P=[0]*n
            for b,(i,j) in enumerate(es):
                if v>>b&1:P[j]|=1<<i
            P=close(P)
            assert whole(P)==hist_literal(P),(P,whole(P),hist_literal(P))
            tests+=1
    for n in [6,7,8]:
        for _ in range(35):
            density=rng.randrange(1,10)
            P=close([sum(1<<i for i in range(j) if rng.randrange(10)<density) for j in range(n)])
            assert whole(P)==hist_literal(P),(P,whole(P),hist_literal(P))
            tests+=1
    print(tests,'full outer-cut histogram comparisons')

if __name__=='__main__':
    main()
