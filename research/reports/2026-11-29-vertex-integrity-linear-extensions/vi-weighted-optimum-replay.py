#!/usr/bin/env python3
"""Exact arbitrary nonnegative-weight optimum LE counting via grouped marked slots."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from importlib.machinery import SourceFileLoader
from itertools import combinations,product
from math import comb,factorial,prod
from pathlib import Path
from random import Random

V=SourceFileLoader('v',str(Path(__file__).with_name('vi-grouped-jump-replay.py'))).load_module()


def best_local(C,R,E,w,cm,order,forced):
    C=set(C)
    inner={(a,b) for a,b in E if a in C and b in C}
    attach={(a,b) for a,b in E if (a in R and b in C) or (a in C and b in R)}
    val=None; P=defaultdict(Q)
    for S in V.edgesets(e for e in inner if w[e]>0):
        if not V.path_choice(S): continue
        before,A=V.quotient(C,inner,S)
        # The same actual component may supply the core representative.
        # Use a disjoint label space for its hypothetical regular copy.
        mp={**cm, **{x: -b-1 for x,b in before.items() if x not in R}}
        EE={(-a-1,-b-1) for a,b in A}|{(mp[a],mp[b]) for a,b in attach}
        gg=V.gap_volume(tuple({-b-1 for b in before.values()}),EE,order,forced)
        if not gg:continue
        score=sum(w[e] for e in S)
        if val is not None and score<val:continue
        if val is None or score>val:
            val=score; P=defaultdict(Q)
        for alpha,c in gg.items():P[len(S),alpha]+=c
    return val,tuple(sorted(P.items()))


def assignments(CS,categories,w,spec,cats,canon):
    # spec slot includes all chosen edges incident to or within that mark,
    # together with its representative component.
    dp={0:(0,1)}
    for C in CS:
        report=dp.copy()
        for s,(base,mass) in dp.items():
            for i,(rep,sel) in enumerate(spec):
                if s>>i&1 or categories[C][0]!=cats[i]: continue
                mp=dict(zip(canon[rep],canon[C]))
                vals=[w[(mp.get(u,u),mp.get(v,v))] for u,v in sel]
                if not all(vals):continue
                value=base+sum(vals)-categories[C][1]
                t=s|(1<<i)
                old=report.get(t)
                if old is None or value>old[0]:report[t]=(value,mass)
                elif value==old[0]:report[t]=(value,mass+old[1])
        dp=report
    return dp.get((1<<len(spec))-1,(None,0))


def optimizer(n,E,anchors,w,first=None):
    R=tuple(sorted(set(anchors)|({first} if first is not None else set())))
    rs=set(R); rix={u:i for i,u in enumerate(R)}
    comps=list(V.components(n,E,rs))
    shapes={C:V.canonical(C,R,E) for C in comps}
    owner={u:C for C in comps for u in C}
    canon={C:shapes[C][1] for C in comps}
    ext={e for e in E if set(e)&rs}
    records={}
    for S in V.edgesets(ext): # enumerate actual arcs only for this exact small replay
        if not V.path_choice(S):continue
        mark={}
        for a,b in S:
            if a not in rs:
                C=owner[a]; z=(rix[b],0); mark[C]=min(mark.get(C,z),z)
            if b not in rs:
                C=owner[b]; z=(rix[a],1); mark[C]=min(mark.get(C,z),z)
        cs=tuple(sorted(mark,key=mark.get))
        codes={u:(-1,rix[u]) for u in rs}
        for i,C in enumerate(cs):
            for j,u in enumerate(canon[C]):codes[u]=(i,j)
        key=tuple(shapes[C][0] for C in cs),tuple(sorted((codes[a],codes[b]) for a,b in S))
        records.setdefault(key,(cs,S))
    best=None; count=0; evaluations=0
    for key,(cs,S) in records.items():
        fixed=[e for e in S if set(e)<=rs]
        if any(not w[e] for e in fixed):continue
        VV=rs|{v for C in cs for v in C}
        internal={e for e in E if set(e)<=VV and not set(e)&rs}
        core={e for e in E if set(e)<=VV}
        for T in V.edgesets(internal):
            chosen=tuple((*S,*T))
            if not V.path_choice(chosen):continue
            cm,A=V.quotient(tuple(VV),core,chosen)
            if first is not None and cm[first]!=first:continue
            blocks=tuple(set(cm.values()))
            spec=[(C,tuple(e for e in chosen if set(e)&set(C))) for C in cs]
            for order in V.all_orders(blocks,A,first):
                data={C:best_local(C,rs,E,w,cm,order,first is not None) for C in comps}
                baseline=sum((v or 0) for v,p in data.values())+sum(w[e] for e in fixed)
                cat={C:((shapes[C][0],p),v or 0) for C,(v,p) in data.items()}
                hist=Counter(x for x,w0 in cat.values())
                choices=[tuple(k for k in hist if k[0]==shapes[C][0]) for C in cs]
                for word in product(*choices):
                    rem=hist-Counter(word)
                    if any(k[1]==() and v for k,v in rem.items()):continue
                    pscore,ways=assignments(comps,cat,w,spec,word,canon)
                    if not ways:continue
                    score=baseline+pscore
                    if best is not None and score<best:continue
                    P={(len(chosen),(0,)*(len(blocks)+1)):Q(1)}
                    for (_,poly),num in rem.items():
                        for _ in range(num): P=V.mul(P,dict(poly))
                    mass=sum(c*prod(factorial(x) for x in g) for (j,g),c in P.items())
                    assert mass.denominator==1 and mass>0
                    if score!=best:best,count=score,0
                    count+=int(mass)*ways
                    evaluations+=1
    return (best,count),evaluations


def literal(n,E,w,first=None):
    C=Counter(sum(w.get(e,0) for e in zip(O,O[1:])) for O in V.all_orders(range(n),E,first))
    return (max(C),C[max(C)]) if C else (None,0)


def main():
    rng=Random(89213); checked=0; ev=0
    for n in range(1,7):
        for _ in range(21):
            pi=list(range(n));rng.shuffle(pi)
            E=V.covers(n,{e for e in combinations(pi,2) if rng.random()<0.31})
            w={e:rng.choice([0,1,2,3,1<<80]) for e in E}
            R=set(rng.sample(range(n),rng.randrange(min(2,n)+1)))
            for first in (None,rng.randrange(n)):
                ans,vis=optimizer(n,E,R,w,first)
                assert ans==literal(n,E,w,first),(n,E,w,R,first,ans,literal(n,E,w,first))
                checked+=1;ev+=vis
    # Three identical two-vertex components with different edge weights.
    n=7;E=frozenset([(0,1),(0,3),(0,5),(1,2),(3,4),(5,6)])
    for _ in range(12):
        w={e:rng.choice([0,1,2,1<<80]) for e in E}
        ans,vis=optimizer(n,E,{0},w)
        assert ans==literal(n,E,w)
        checked+=1;ev+=vis
    print(f'{checked} exact weighted optima/counts and {ev} feasible grouped optimizing states')


def exact_score_lower_bound():
    def multiplier(m,j):
        c=sum((-1)**i*comb(m-j,i)*(factorial(2*m+1-j-i)//2**(m-j-i))
              for i in range(m-j+1))
        assert c>0
        return c

    for m in range(1,5):
        E={(2*i,2*i+1) for i in range(m)}
        H=Counter(frozenset(zip(O,O[1:])) & E for O in V.all_orders(range(2*m+1),E))
        assert len(H)==2**m
        assert all(mass==multiplier(m,len(S)) for S,mass in H.items())

    tests=0
    rng=Random(1298)
    for r in range(1,6):
        for _ in range(40):
            vals=[rng.randrange(1,101) for i in range(r)]
            K=1+sum(vals);T=rng.randrange(K)
            goal=T+K*sum(3**i for i in range(r))
            ws=[K*3**i+bonus for i,v in enumerate(vals) for bonus in (0,v)]
            H=Counter({0:1})
            for w in ws:
                H=H+Counter({s+w:c for s,c in H.items()})
            want=sum(sum(v for i,v in enumerate(vals) if mask>>i&1)==T
                     for mask in range(1<<r))
            assert H[goal]==want
            tests+=1
    print(f'30 literal bump-family multipliers; {tests} ternary count reductions')


if __name__=='__main__':
    main()
    exact_score_lower_bound()
