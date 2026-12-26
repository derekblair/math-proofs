"""Literal local-pattern replay for signed bump optimization."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from random import Random

V=SourceFileLoader('v',str(Path(__file__).with_name('vi-grouped-jump-replay.py'))).load_module()

from math import factorial,prod


def gap_ie(words,negative,first,last):
    """Literal IE for a fixed first/last original quotient block."""
    N=sum(map(len,words))
    if N<2 or first==last:return 0
    pol=[((),1)]
    for w in words:
        if not w:continue
        bad=[j for j in range(len(w)-1) if negative(w[j],w[j+1])]
        a=w[0]==first;b=w[-1]==last
        vals=Counter()
        for S in V.edgesets(bad):
            length=len(w)-len(S)
            if a and b and length<2:continue
            r=length-a-b
            vals[r]+=(-1)**len(S)
        pol=[(q+(r,),c*m) for q,c in pol for r,m in vals.items() if m]
    return sum(c*(factorial(sum(q))//prod(factorial(v) for v in q)) for q,c in pol)

def gap_count(words,touches,begin,end,big):
    def bad(a,b):return a is not None and b is not None and touches(a,b)
    L=sum(map(len,words))
    if big:
        return sum(gap_ie(words,touches,w[0],z[-1]) for w in words for z in words
                   if w and z and not bad(begin,w[0]) and not bad(z[-1],end))
    c=tuple(map(len,words))
    @lru_cache(None)
    def go(at,prev):
        if sum(at)==L:return int(not bad(prev,end))
        out=0
        for i,idx in enumerate(at):
            if idx==c[i]:continue
            x=words[i][idx]
            if not bad(prev,x):
                out+=go(at[:i]+(idx+1,)+at[i+1:],x)
        return out
    return go((0,)*len(c),begin)

def ie_audit():
    rng=Random(669219);checks=0
    for _ in range(500):
        counts=[rng.randrange(1,5) for j in range(rng.randrange(1,5))]
        words=tuple(tuple((j,p) for p in range(n)) for j,n in enumerate(counts))
        if sum(counts)<2*max(counts)+1:continue
        allwords=[(w[p],w[p+1]) for w in words for p in range(len(w)-1)]
        negative={e for e in allwords if rng.randrange(2)}
        f,l=rng.choice(words)[0],rng.choice(words)[-1]
        fn=lambda a,b:(a,b) in negative
        @lru_cache(None)
        def cnt(at,prev):
            if sum(at)==sum(counts):return int(prev==l)
            out=0
            for j,pos in enumerate(at):
                if pos==counts[j]:continue
                x=words[j][pos]
                if prev is None and x!=f or fn(prev,x):continue
                out+=cnt(at[:j]+(pos+1,)+at[j+1:],x)
            return out
        assert gap_ie(words,fn,f,l)==cnt((0,)*len(words),None)
        checks+=1
    return checks

def count_optimal(n,E,A,W,slack=False):
    got=None;count=0;large_seen=0
    C=tuple(V.components(n,E,A))
    own={x:i for i,S in enumerate(C) for x in S}
    b=max(map(len,C),default=0); cut=(3 if slack else 2)*b+1
    nz=[e for e in E if W[e]!=0]
    neg=lambda x,y: W.get((x,y),0)!=0 if slack else W.get((x,y),0)<0
    for T in V.edgesets(nz):
        if not V.path_choice(T):continue
        score=sum(W[e] for e in T)
        if got is not None and score<got:continue
        H,Q=V.quotient(tuple(range(n)),E,T)
        tail={h:h for h in H.values()}
        nxt=dict(T)
        for h in tail:
            while tail[h] in nxt: tail[h]=nxt[tail[h]]
        J={own[x] for e in T if set(e)&A for x in e if x not in A}
        core={H[x] for x in A|{x for i in J for x in C[i]}}
        E0={(u,v) for u,v in Q if u in core and v in core}
        for order in V.all_orders(core,E0):
            L=len(order)
            pos={v:2*j+1 for j,v in enumerate(order)}
            decks=[]
            for i,S in enumerate(C):
                if i in J:continue
                U=tuple(sorted({H[x] for x in S})); P=set(U)
                links={(u,v) for u,v in Q if (u in P or v in P)}
                assert all(u in P|core and v in P|core for u,v in links)
                options=[]
                for X in permutations(U):
                    rank={x:j for j,x in enumerate(X)}
                    if any(u in P and v in P and rank[u]>rank[v] for u,v in links):continue
                    for g in product(range(L+1),repeat=len(X)):
                        if any(x>y for x,y in zip(g,g[1:])):continue
                        lev=pos|{v:2*j for v,j in zip(X,g)}
                        if any(lev[u]>lev[v] for u,v in links):continue
                        options.append(tuple(tuple(v for v,k in zip(X,g) if k==j) for j in range(L+1)))
                decks.append(options)
            for pattern in product(*decks):
                ways=1
                for g in range(L+1):
                    words=tuple(w[g] for w in pattern)
                    big=sum(map(len,words))>=cut and sum(map(len,words))>=2
                    large_seen+=big
                    ways*=gap_count(words,lambda a,b:neg(tail[a],b),
                                    order[g-1] if g else None,order[g] if g<L else None,big)
                    if not ways:break
                if ways:
                    if got is None or score>got:got=score;count=ways
                    elif score==got:count+=ways
    return got,count,large_seen

def replay():
    rng=Random(731992)
    fixtures=[]
    for n in range(1,8):
        for _ in range(24):
            E=V.covers(n,[(i,j) for i,j in combinations(range(n),2) if rng.random()<.31])
            W={e:rng.choice([-(1<<80),-5,-2,-1,0,1,2,3,1<<80]) for e in E}
            A=set(rng.sample(range(n),rng.randrange(min(n,3)+1)))
            fixtures.append((n,E,A,W))
    # Disjoint chains give large gaps with actual forbidden inter-block adjacencies.
    E={(0,1),(2,3),(4,5)}
    for t in product((-2,-1,2),repeat=3):
        fixtures.append((7,E,set(),dict(zip(sorted(E),t))))
    fixtures.extend((8,E,set(),dict(zip(sorted(E),t))) for t in product((-2,1),repeat=3))
    large=[0,0]
    for n,E,A,W in fixtures:
        hist=Counter(sum(W.get(e,0) for e in zip(O,O[1:])) for O in V.all_orders(range(n),E))
        for slack in (False,True):
            score,k,l=count_optimal(n,E,A,W,slack)
            assert (score,k)==(max(hist),hist[max(hist)]),(n,E,A,W,slack,score,k,hist)
            large[slack]+=l
    print(len(fixtures),'signed optimum scores and counts at each cutoff;',large,
          'large-gap evaluations at 2b+1 and 3b+1 respectively')
if __name__=='__main__':
    print(ie_audit(),'literal IE endpoint checks')
    replay()
