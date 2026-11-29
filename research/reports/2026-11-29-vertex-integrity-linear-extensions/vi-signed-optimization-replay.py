"""Literal local-pattern replay for signed bump optimization."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from random import Random

V=SourceFileLoader('v',str(Path(__file__).with_name('vi-grouped-jump-replay.py'))).load_module()

def fixed_word(c,A,B):
    L=sum(c)
    if L==1:return A==B and c[A]==1
    if L<2 or c[A]<1 or c[B]<1 or (A==B and c[A]<2):return False
    return all(x<=L-x-1+(i==A)+(i==B) for i,x in enumerate(c) if x)

def literal_word(c,A,B):
    @lru_cache(None)
    def f(c,last):
        if not sum(c):return last==B
        for j,x in enumerate(c):
            if x and j!=last and f(c[:j]+(x-1,)+c[j+1:],j):return True
        return False
    return bool(c[A] and f(c[:A]+(c[A]-1,)+c[A+1:],A))

def word_audit():
    checks=0
    for m in range(1,6):
        for c in product(range(4),repeat=m):
            for a,b in product(range(m),repeat=2):
                assert fixed_word(c,a,b)==literal_word(c,a,b),(c,a,b)
                checks+=1
    return checks

def selected_optimizer(n,E,A,W):
    got=None;large_seen=0;absorbed_seen=0
    C=tuple(V.components(n,E,A))
    own={x:i for i,S in enumerate(C) for x in S}
    b=max(map(len,C),default=0); cut=2*b+1
    nz=[e for e in E if W[e]!=0]
    neg=lambda x,y: W.get((x,y),0)<0
    for T in V.edgesets(nz):
        if not V.path_choice(T):continue
        score=sum(W[e] for e in T)
        if got is not None and score<=got:continue
        H,Q=V.quotient(tuple(range(n)),E,T)
        tail={h:h for h in H.values()}
        nxt=dict(T)
        for h in tail:
            while tail[h] in nxt: tail[h]=nxt[tail[h]]
        J={own[x] for e in T if set(e)&A for x in e if x not in A}
        absorbed_seen+=bool(J)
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
            def ok(words,a,d):
                c=tuple(map(len,words)); N=sum(c)
                if N>=cut and N>=2:
                    for i,x in enumerate(words):
                        if not x or (a is not None and neg(tail[a],x[0])):continue
                        for j,y in enumerate(words):
                            if not y or (d is not None and neg(tail[y[-1]],d)):continue
                            if fixed_word(c,i,j):return True,True
                    return False,True
                def snake(at,prev):
                    if sum(at)==N:return d is None or prev is None or not neg(tail[prev],d)
                    for j,k in enumerate(at):
                        if k==c[j]:continue
                        x=words[j][k]
                        if prev is not None and neg(tail[prev],x):continue
                        if snake(at[:j]+(k+1,)+at[j+1:],x):return True
                    return False
                return snake((0,)*len(words),a),False
            for pattern in product(*decks):
                okall=True
                for g in range(L+1):
                    yes,islarge=ok(tuple(w[g] for w in pattern),order[g-1] if g else None,order[g] if g<L else None)
                    large_seen+=islarge
                    if not yes:okall=False;break
                if okall:
                    got=score
                    break
            if got==score:break
    return got,large_seen,absorbed_seen

def replay():
    rng=Random(731992)
    tests=large=absorb=0
    for n in range(1,8):
        for _ in range(24):
            E=V.covers(n,[(i,j) for i,j in combinations(range(n),2) if rng.random()<.31])
            W={e:rng.choice([-(1<<80),-5,-2,-1,0,1,2,3,1<<80]) for e in E}
            A=set(rng.sample(range(n),rng.randrange(min(n,3)+1)))
            score,l,k=selected_optimizer(n,E,A,W)
            expected=max(sum(W.get(e,0) for e in zip(O,O[1:])) for O in V.all_orders(range(n),E))
            assert score==expected,(n,E,A,W,score,expected)
            tests+=1;large+=l;absorb+=k
    print(tests,'signed posets,',large,'large gap checks,',absorb,'selected crossing tests')
if __name__=='__main__':
    print(word_audit(),'literal endpoint word checks')
    replay()
