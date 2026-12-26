"""Small exact check of bump moments, quotient, and touched-type multiplicities."""
from itertools import permutations, combinations
from collections import Counter
from math import comb, perm

def subset(items):
    items=tuple(items)
    for j in range(len(items)+1):
        yield from combinations(items,j)

def transitive_reduction(n,E):
    C=set(E)
    for j in range(n):
        for i in range(j):
            if (i,j) in C:
                C.update((i,k) for k in range(j+1,n) if (j,k) in C)
    return frozenset((i,k) for i,k in C if not any((i,j) in C and (j,k) in C for j in range(i+1,k)))

def components(n,E,W):
    V=set(range(n))-set(W); answer=[]
    while V:
        c={min(V)}
        while True:
            d=c|{v for x,y in E for u,v in [(x,y),(y,x)] if u in c and v in V}
            if c==d: break
            c=d
        V-=c
        answer.append(c)
    return answer

def grouped_core(n,E,W):
    cs=components(n,E,W)
    A=set(W); names={}
    for c in cs:
        ext={}
        w={a:len(c)+j for j,a in enumerate(sorted(A))}
        for order in permutations(sorted(c)):
            label={v:j for j,v in enumerate(order)} | w
            profile=(len(c),tuple(sorted((label[x],label[y]) for x,y in E if (x in c or y in c) and x in label and y in label)))
            ext[(profile,order)]=label
        key=min(ext)
        for x in c: names[x]=(frozenset(c),key[0],ext[key][x])
    type_count=Counter(names[min(c)][1] for c in cs)
    cross=[(x,y) for x,y in E if x in A or y in A]
    sigs=Counter()
    def slot(v,i):return (v,i)
    for S in subset(cross):
        if len({i for i,j in S})<len(S) or len({j for i,j in S})<len(S):continue
        touched={}
        for x,y in S:
            if x not in A:touched.setdefault(names[x][0],[]).append(slot(y,0))
            if y not in A:touched.setdefault(names[y][0],[]).append(slot(x,1))
        order=sorted(touched,key=lambda c:min(touched[c]))
        pos={c:i for i,c in enumerate(order)}
        lab=lambda v:(0,v) if v in A else (1,pos[names[v][0]],names[v][2])
        profiles=tuple(names[min(c)][1] for c in order)
        sigs[(profiles,tuple(sorted((lab(x),lab(y)) for x,y in S)))]+=1
    for (profiles,_),m in sigs.items():
        expected=1
        for k,j in Counter(profiles).items():expected*=perm(type_count[k],j)
        assert m==expected
    return len(sigs)

def hist_replay(n,E):
    actual=Counter()
    for P in permutations(range(n)):
        idx={v:i for i,v in enumerate(P)}
        if all(idx[x]<idx[y] for x,y in E):
            actual[P[0],sum((x,y) in E for x,y in zip(P,P[1:]))]+=1
    moments=Counter()
    for S in subset(E):
        if len({x for x,y in S})<len(S) or len({y for x,y in S})<len(S):continue
        nxt=dict(S);starts=set(range(n))-{y for x,y in S}; paths={}
        for v in starts:
            Q=[v]
            while Q[-1] in nxt:Q.append(nxt[Q[-1]])
            paths[v]=Q
        mp={q:v for v,Q in paths.items() for q in Q}
        assert len(mp)==n
        assert all(mp[x]!=mp[y] for x,y in E-set(S))
        quotient={(mp[x],mp[y]) for x,y in E-set(S)}
        for P in permutations(starts):
            idx={v:i for i,v in enumerate(P)}
            if all(idx[x]<idx[y] for x,y in quotient):
                moments[P[0],len(S)]+=1
    for v in range(n):
        for j in range(n):
            assert moments[v,j]==sum(comb(k,j)*a for (w,k),a in actual.items() if w==v and k>=j)

hists=sigs=0
for n in range(1,6):
    seen={transitive_reduction(n,E) for E in subset(combinations(range(n),2))}
    for E in seen:
        hist_replay(n,E);hists+=1
        for W in [(),(0,),(n-1,),tuple(range(min(2,n)))]:sigs+=grouped_core(n,E,W)
# Repeated isomorphic nontrivial components touched from opposite slots.
E=frozenset([(0,1),(1,2),(2,7),(0,3),(3,4),(4,7),(0,5),(5,6),(6,7)])
hist_replay(8,E);hists+=1
sigs+=grouped_core(8,E,(0,7))
print(hists,'first-conditioned exact histogram checks;',sigs,'core-type multiplicity records')
