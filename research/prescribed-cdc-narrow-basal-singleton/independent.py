#!/usr/bin/env python3
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import Counter
import random
import sys
from dirty import L,R,fk,count_small,closed

def words(f,k):
    out=[]
    while f:
        q=f&-f;j=q.bit_length()-1;f^=q
        p,v=divmod(j,1<<(k-1))
        p|=((p.bit_count()&1)<<(k-1));v|=((1^(v.bit_count()&1))<<(k-1))
        out.append(tuple(2*((p>>i)&1)+((v>>i)&1)for i in range(k)))
    return out
def truth(f):
    k=len(f[0]);return len({j for j in range(k) if any(w[j] for w in f)})==k
def pointed(f,exclusive,retained):
    b={}
    for w in f:
        for i,P in enumerate((L,R)):
            e=tuple(P[w[j]] for j in exclusive)
            v=tuple(P[w[j]] for j in retained)
            x=sum(a*4**p for p,a in enumerate(reversed(v)))
            if e not in b:b[e]=[0,0]
            b[e][i]|=1<<x
    return tuple(sorted(Counter(tuple(v) for v in b.values()).items()))
def spec_rows(rows,k,ex_n,first_only=False):
    S={}
    for p in rows:
        # Choose the identities of exclusive labels among exactly the dirty ones.
        D=set(range(k))-closed(p)
        for ex in combinations(sorted(D),ex_n):
            shared=tuple(j for j in range(k)if j not in ex)
            V=(shared,)if first_only else permutations(shared)
            for s in V:
                S.setdefault(pointed(p,ex,s[:-1]),(p,ex,s))
    return S
def verify_sample(X,Y,seed=0):
    rng=random.Random(seed)
    for _ in range(32):
        A,a,p=rng.choice(list(X.values()))
        B,b,q=rng.choice(list(Y.values()))
        k=len(p)+len(a)+len(b)
        def wire(F,e,h,i):
            q=[]
            for f in F:
                y=[0]*k
                for j,x in enumerate(h):y[j]=f[x]
                for j,x in enumerate(e):y[len(h)+i+j]=f[x]
                q.append(tuple(y))
            return q
        Aa=wire(A,a,p,0);Bb=wire(B,b,q,len(a))
        truth=len(fk(Aa,Bb))
        U=pointed(A,a,p[:-1]);V=pointed(B,b,q[:-1])
        def xors(u,v):
            return {a^b for a in range(u.bit_length())if u>>a&1
                         for b in range(v.bit_length())if v>>b&1}
        exact=sum(q*r*len(xors(s,t2)|xors(t,s2))
                  for (s,t),q in U for (s2,t2),r in V)
        assert truth==exact
def out_case(w,name,h,X,Y,counts):
    assert (len(X),len(Y))==counts
    verify_sample(X,Y,len(X))
    print(name,h,len(X),len(Y),file=w)
    for A in (X,Y):
        for a in sorted(A):
            print(len(a),*(u for k,p in a for u in (*k,p)),file=w)
    print("independent actual-projection families",name,len(X),len(Y),"32 literal full-profile comparisons pass")
def main():
    T3=list(f for f in count_small(3) if truth(list(f)))
    T4=[]
    for l in open(sys.argv[1]):
        f,g=(int(x,16) for x in l.split())
        w=words(f,4)
        if truth(w):T4.append(w)
    T5=[]
    for l in open(sys.argv[2]):
        q=l.split()
        if q[0]!='31':continue
        w=words(sum(int(x,16)<<(64*i)for i,x in enumerate(q[3:])),5)
        assert truth(w) and len(closed(w))>=2
        T5.append(w)
    # All labelled support4 rows are supplied, so one fixed exclusive frame suffices.
    X44={pointed(a,(2,3),(0,)):(a,(2,3),(0,1)) for a in T4 if not closed(a)&{2,3}}
    X35={pointed(a,(2,),(0,)):(a,(2,),(0,1)) for a in T3 if 2 not in closed(a)}
    Y35=spec_rows(T5,5,3)
    X45={pointed(a,(3,),(0,1)):(a,(3,),(0,1,2)) for a in T4 if 3 not in closed(a)}
    Y45=spec_rows(T5,5,2)
    X55=spec_rows(T5,5,1,True)
    Y55=spec_rows(T5,5,1)
    with open(sys.argv[3],"w")as w:
        for name,h,X,Y,c in [('44',4,X44,X44,(2390,2390)),('35',4,X35,Y35,(33,61)),
                             ('45',16,X45,Y45,(6918,2070)),('55',64,X55,Y55,(901,15085))]:
            out_case(w,name,h,X,Y,c)
if __name__=="__main__":main()
