"""Independent plain binary NFA replay: exponential finite low-count witness."""
from functools import reduce
from itertools import product
from collections import Counter,defaultdict
from random import Random

DIGITS=(0,1)
ALPHA=(0,1,2) # 2 is a separator, 3 is the branch-selection marker.

def error_nfa(k):
    """Return an epsilon-free NFA with several starts recognizing all but the transcript."""
    E=defaultdict(set); I=set(); F=set()
    def edge(s,c,t):E[s,c].add(t)
    def loop(s,letters):
        for c in letters:edge(s,c,s)
    dead=('malformed',)
    loop(dead,ALPHA);I.add(('len',0));F.add(dead)
    for i in range(k+1):
        a=('len',i)
        if i<k:
            F.add(a)
            for c in DIGITS:edge(a,c,('len',i+1))
            edge(a,2,dead)
        else:
            for c in DIGITS:edge(a,c,dead)
            edge(a,2,('len',0))
    start=('first',);bad=('accept',)
    I.add(start);F.add(bad);loop(bad,ALPHA)
    edge(start,0,start);edge(start,1,bad)
    seek=('last',);tail=('zero',)
    I.add(seek);loop(seek,ALPHA);edge(seek,0,tail);loop(tail,DIGITS);F.add(tail)
    seek=('seek-block',);begin=('begin-block',)
    I.update((seek,begin));loop(seek,ALPHA);edge(seek,2,begin)
    edge(begin,1,('all-ones',1))
    for i in range(1,k):edge(('all-ones',i),1,('all-ones',i+1))
    edge(('all-ones',k),2,bad)
    for c in DIGITS:
        edge(begin,c,('carry',c));edge(begin,c,('gap',k,1-c))
        for t in DIGITS:
            edge(('carry',t),c,('carry',t&c))
            edge(('carry',t),c,('gap',k,t^c))
    for r in range(k,0,-1):
        for b in DIGITS:
            for c in ALPHA:edge(('gap',r,b),c,('gap',r-1,b))
    for b in DIGITS:edge(('gap',0,b),1-b,bad)
    return E,I,F

def binary_nfa(k):
    E,I,F=error_nfa(k)
    s=('start',);q=('baseline',);T=defaultdict(set)
    T[s,3].add(q)
    T[s,3].update((x,0) for x in I)
    for c in ALPHA:T[q,c].add(q)
    for (x,c),L in E.items():
        for a in DIGITS:T[(x,a),c].update((y,b) for y in L for b in DIGITS)
    S=defaultdict(set)
    for (x,c),L in T.items():
        a,b=divmod(c,2)
        mid=('prefix',x,a);S[x,a].add(mid); S[mid,b].update(L)
    finals={q}|{(x,a) for x in F for a in DIGITS}
    states={s}|{x for x,a in S}|set().union(*S.values())
    return S,s,finals,len(states)

def count(T,I,F,w):
    D=Counter(I)
    for c in w:
        H=Counter()
        for q,x in D.items():
            for p in T[q,c]:H[p]+=x
        D=H
    return sum(D[q] for q in F)

def transcript(k):
    blocks=[tuple((i>>j)&1 for j in range(k)) for i in range(2**k)]
    return reduce(lambda a,b:a+(2,)+b,blocks)

def binary(w):
    return tuple(b for c in (3,)+w for b in divmod(c,2))

if __name__=='__main__':
    rng=Random(47405);checks=0
    for k in range(1,9):
        W=transcript(k);E,I,F=error_nfa(k)
        N,s,G,d=binary_nfa(k)
        tests=[W]
        for i in range(len(W)):
            for c in ALPHA:
                if c!=W[i]: tests.append(W[:i]+(c,)+W[i+1:])
        tests.extend(W[:j] for j in sorted({0,1,k,len(W)//2,len(W)-1}))
        for m in range(7):
            if k<=4:tests.extend(product(ALPHA,repeat=m))
        for _ in range(80):tests.append(tuple(rng.choice(ALPHA) for _ in range(rng.randrange(60))))
        if k>4:tests=tests[:1]+rng.sample(tests[1:],min(40,len(tests)-1))
        for w in tests:
            count0=count(E,I,F,w)
            assert (count0==0)==(w==W)
            assert count(N,[s],G,binary(w))==1+count0*(2**len(w))
            checks+=1
        assert count(N,[s],G,binary(W)[:-1])==0
        assert d==22*k+63
        print(k,d,len(binary(W)), 'count-one transcript length')
    print(checks,'error-monitor / binary amplification exact tests')
