from collections import defaultdict
from itertools import combinations
from random import Random
from marked_rect import marked_count
from replay import once

def edge(a,b):
    return (a,b) if a<b else (b,a)

def count(n,W,T,R,D,Q):
    assert R<=T<=W.keys()
    assert all(u<v for u,v in W)
    g=[{} for _ in range(n)]
    for (u,v),w in W.items():
        g[u][v]=g[v][u]=w
    total=0
    for e in sorted(R):
        u,v=e
        if len(g[u])>len(g[v]): u,v=v,u
        for a,w in g[u].items():
            if a not in g[v]: continue
            f,h=edge(u,a),edge(v,a)
            if f in R and f<e or h in R and h<e: continue
            total+=W[e]*w*g[v][a]
    lab={}
    tg=defaultdict(list)
    resid=T-R
    for u,v in resid:
        tg[u].append(v)
        tg[v].append(u)
    L=0
    for u in tg:
        if u in lab: continue
        lab[u]=L; stack=[u]
        while stack:
            v=stack.pop()
            for z in tg[v]:
                if z in lab: continue
                lab[z]=L; stack.append(z)
        L+=1
    edge_lists=[{} for _ in range(L)]
    masks=[set() for _ in range(L)]
    for e,w in W.items():
        if e in R: continue
        u,v=e
        for i in {lab.get(u),lab.get(v)}-{None}:
            edge_lists[i][e]=w
        if e in resid: masks[lab[u]].add(e)
    volume=sum(len(w) for w in edge_lists)
    assert volume<=2*sum(u in lab or v in lab for u,v in W if (u,v) not in R)
    for ww,tt in zip(edge_lists,masks):
        names=sorted({v for e in ww for v in e})
        idx={u:i for i,u in enumerate(names)}
        w={(idx[u],idx[v]):x for (u,v),x in ww.items()}
        t={(idx[u],idx[v]) for u,v in tt}
        total+=marked_count(len(names),w,t,D,Q)
    return total

if __name__=='__main__':
    rng=Random(8141)
    for i in range(1200):
        n=rng.randrange(1,17)
        W={e:rng.randrange(-8,9) for e in combinations(range(n),2) if rng.randrange(3)}
        T={e for e in W if rng.randrange(6)==0}
        R={e for e in T if rng.randrange(3)==0}
        assert count(n,W,T,R,rng.randrange(1,5),rng.randrange(1,5))==once(n,W,T)
    for q in (3,4):
        a=q*q
        n=a+q**3
        T={(i,j) for i,j in combinations(range(a),2) if i//q==j//q}
        W={e:rng.randrange(-8,9) for e in T}
        W.update({(i,j):rng.randrange(-8,9) for i in range(a) for j in range(a,n)})
        # Add a bridge to the mask, then cut it.
        R={(0,q)}
        W[0,q]=7
        assert count(n,W,T|R,R,1,1)==once(n,W,T|R)
    print('1,200 signed separator cases and two forced connected-mark clique/apex cases')
