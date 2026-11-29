"""Literal binary NFA vs independent recursive grammar counts."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import floor, log2

def transitions(r):
    # Encode modes: 0=waiting, j=active level j>0, -1=done.
    T={}
    for prev in range(r+1):
        for mode in range(-1,r+1):
            for c in range(1,r+1):
                if not (c==1 or 1<=prev<r and c==prev+1):continue
                if mode==0:
                    v=[((c,0),1)]
                    if c==1 and prev!=1:
                        v.extend(((c,j),2 if j==1 else 1)
                                 for j in range(1,prev if prev else r+1))
                elif mode==-1:
                    v=[((c,-1),1)]
                else:
                    v=[((c,mode),2 if c==mode else 1)] if c<=mode else [((c,-1),1)]
                T[(prev,mode),c]=v
    return T

def binary_nfa(r):
    T=transitions(r); S=defaultdict(set)
    for (u,c),nbr in T.items():
        for a in (0,1):
            old=(u,a); start=old
            for j in range(1,c):
                new=(old,j,'prefix');S[start,1].add(new);start=new
            for v,m in nbr:
                S[start,0].update((v,b) for b in range(m))
    return S,((0,0),0),{((r,j),b) for j in range(-1,r+1) if j for b in (0,1)}

def count(A,w):
    T,s,F=A; U=Counter({s:1})
    for t in w:
        V=Counter()
        for u,p in U.items():
            for v in T.get((u,t),()):V[v]+=p
        U=V
    return sum(U[u] for u in F)

def encode(w):
    return tuple(b for c in w for b in (1,)*(c-1)+(0,))

def decode(bits,r):
    c=1;out=[]
    for b in bits:
        if b:
            c+=1
            if c>r:return None
        else:out.append(c);c=1
    return tuple(out) if c==1 else None

def arities(w,r):
    if not w:return None
    if r==1:
        return [len(w)] if all(x==1 for x in w) else None
    if w[-1]!=r:return None
    a=p=0;out=[]
    for i,c in enumerate(w):
        if c!=r:continue
        old=arities(w[p:i],r-1)
        if old is None:return None
        out.extend(old);p=i+1;a+=1
    return [a]+out

def expected(w,r):
    ar=arities(w,r) if w is not None else None
    return sum(2**x for x in ar) if ar else 0

@cache
def best(r,n):
    if r==1:return 2**n if n>=1 else None
    prev=[None]*(n+1);prev[0]=0
    ans=[]
    for k in range(1,n//r+1):
        cur=[None]*(n+1)
        for i,x in enumerate(prev):
            if x is None:continue
            for j in range(i+r+1,n+1):
                y=best(r-1,j-i-r)
                if y is not None:
                    z=x+y;cur[j]=z if cur[j] is None else min(cur[j],z)
        if cur[n] is not None:ans.append(cur[n]+2**k)
        prev=cur
    return min(ans) if ans else None

def balanced(r,n):
    t=n**(1/r)
    ks=[floor(t+((r+1)/2-i)*log2(t)) for i in range(1,r)]
    N=1; overhead=0
    for i,k in enumerate(ks,1):
        N*=k;overhead+=(r+1-i)*N
    if min(ks,default=1)<1 or n-overhead<N:
        return (1,)*(n-sum(range(2,r+1)))+tuple(range(2,r+1))
    q,h=divmod(n-overhead,N)
    words=[(1,)*(q+(i<h)) for i in range(N)]
    for j,k in enumerate(reversed(ks),2):
        words=[tuple(c for w in words[a:a+k] for c in w+(j,)) for a in range(0,len(words),k)]
    assert len(words)==1
    return words[0]

if __name__=='__main__':
    tests=0
    for r in range(1,6):
        A=binary_nfa(r)
        for n in range(13):
            pos=[]
            for bits in product((0,1),repeat=n):
                v=count(A,bits)
                assert v==expected(decode(bits,r),r)
                if v:pos.append(v)
                tests+=1
            assert (min(pos) if pos else None)==best(r,n)
        for n in range(max(1,sum(range(1,r+1))),200):
            w=balanced(r,n);bits=encode(w)
            assert len(bits)==n and count(A,bits)==expected(w,r)>0
            tests+=1
        near=[(n,best(r,n)) for n in (20,40,60)]
        print('depth',r,'minimum counts at lengths 20, 40, 60:',near)
    print(tests,'literal binary vs recursive grammar, including exact short-length minima')
