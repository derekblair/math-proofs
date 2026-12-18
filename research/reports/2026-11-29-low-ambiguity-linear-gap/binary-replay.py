from itertools import product
from collections import defaultdict, Counter
from random import Random

def count(T,F,w):
    A={('start',):1}
    for c in w:
        B=Counter()
        for a,x in A.items():
            for q in T[a,c]:B[q]+=x
        A=B
    return sum(x for a,x in A.items() if a in F)

def reduce(D):
    T=defaultdict(set);F={('baseline',1)}
    s=('start',)
    T[s,4].add(('baseline',0))
    for c in (0,1):T[('baseline',0),c].add(('baseline',0))
    T[('baseline',0),2].add(('baseline',1))
    T[('baseline',1),3].add(('baseline',1))
    for i,(B,G) in enumerate(D):
        T[s,4].add((i,0,0))
        for x,Y in enumerate(B):
            for a in (0,1):
                for c,z in enumerate(Y):T[(i,x,a),c].update((i,z,b) for b in (0,1))
                if x not in G:T[(i,x,a),2].add((i,'tail',0))
        for b in (0,1):
            F.add((i,'tail',b));T[(i,'tail',b),3].update((i,'tail',c) for c in (0,1))
    S=defaultdict(set)
    for (a,c),B in tuple(T.items()):
        u,v,w=encode_symbol(c)
        S[a,u].add((a,u));S[(a,u),v].add((a,u,v));S[(a,u,v),w].update(B)
    return S,F

def encode_symbol(x):return (x>>2,(x>>1)&1,x&1)
def encode(w):return tuple(b for x in w for b in encode_symbol(x))
def expected(D,w):
    if not w or w[0]!=4 or w.count(2)!=1:return 0
    j=w.index(2);P=w[1:j];Q=w[j+1:]
    if not all(c<2 for c in P) or not all(c==3 for c in Q):return 0
    rejected=0
    for B,G in D:
        a=0
        for c in P:a=B[a][c]
        rejected+=a not in G
    return 1+rejected*2**(len(w)-2)

if __name__=='__main__':
    rng=Random(38927);tests=0
    for q in range(24):
        D=[]
        for _ in range(rng.randrange(1,5)):
            n=rng.randrange(1,6)
            D.append((tuple((rng.randrange(n),rng.randrange(n)) for _ in range(n)),{i for i in range(n) if rng.randrange(2)}))
        S,F=reduce(D)
        W=[(4,)+w+(2,)+(3,)*m for n in range(5) for w in product(range(2),repeat=n) for m in range(5)]
        W+=list(w for n in range(4) for w in product(range(8),repeat=n))
        for w in W:
            bits=encode(w)
            assert count(S,F,bits)==expected(D,w)
            assert count(S,F,bits+(0,))==count(S,F,bits+(1,0))==0
            tests+=3
    print(tests,'literal binary, epsilon-free, no-parallel-arc count/invalid checks')
