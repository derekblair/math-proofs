from itertools import combinations,product
def graph(E):
    g={}
    for a,b in E:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
    return g
def paths(G,u,v,pre=()):
    if u==v:yield pre+(u,);return
    for w in sorted(G[u]-set(pre)):
        yield from paths(G,w,v,pre+(u,))
def cycles(G):
    for v in G:
        for u in G[v]:
            if u<=v:continue
            for P in paths(G,u,v):
                if len(P)>=3 and min(P)==v:yield P
def edges(G):
    return [(u,v) for u in G for v in G[u] if u<v]
def expansion(G,R):
    arm=lambda v,u:(v,-1) if v in R else (v,u)
    es=[(arm(u,v),arm(v,u)) for u,v in edges(G)]
    es += [(arm(v,a),arm(v,b)) for v in G if v not in R for a,b in combinations(G[v],2)]
    return graph(es),arm
def lift(route,R,arm,cycle,k):
    out=[]
    for i,v in enumerate(route):
        if v in R:out.append((v,-1));continue
        prev=route[i-1];nxt=route[(i+1)%len(route)]
        out.append(arm(v,prev))
        if k:
            out.append((v,-2));k-=1
        out.append(arm(v,nxt))
    assert not k
    return out
examples=[
    [(u,v) for u,v in combinations(range(4),2) if (u,v)!=(0,1)],
    [(u,v) for u,v in combinations(range(8),2) if (u^v).bit_count()==1 and (u,v)!=(0,1)],
    [tuple(sorted((i,(i+1)%5))) for i in range(5) if i!=0]+[(i,i+5) for i in range(5)]+[tuple(sorted((i+5,5+(i+2)%5))) for i in range(5)],
]
pc=cc=0
for E in examples:
    G=graph(E)
    assert all(len(z)==(2 if v in (0,1) else 3) for v,z in G.items())
    for n in range(len(G)-1):
        for extra in combinations(set(G)-{0,1},n):
            R=set(extra)|{0,1}
            if any(u in R and v in R for u,v in E):continue
            H,arm=expansion(G,R)
            assert all(len(N)==(2 if v[0] in (0,1) else 3) for v,N in H.items())
            for cyc,routes in [(False,paths(G,0,1)),(True,cycles(G))]:
                for route in routes:
                    t=sum(v not in R for v in route)
                    l=len(route)-1+int(cyc)
                    target=(2*l if cyc else 2*l-1)
                    k=target-l-t
                    assert 0<=k<=t
                    out=lift(route,R,arm,cyc,k)
                    for i,mark in enumerate(out):
                        if mark[1]==-2:
                            out[i]=next(iter((H[out[i-1]]&H[out[(i+1)%len(out)]])-{out[i-1],out[(i+1)%len(out)]}))
                    assert len(out)==len(set(out))
                    assert all(v in H[u] for u,v in zip(out,out[1:]+(out[:1] if cyc else [])))
                    assert len(out)-1+int(cyc)==target
                    if cyc:cc+=1
                    else:pc+=1
for j,x,y in product((2,3),range(2,75),range(2,75)):
    s=2*j+2
    assert (2*x-1)+(2*y-1)+s==2*(x+y+j)
    assert (2*x-1)+(y-1)+y+s==2*(x+y+j)
print(f'PASS: {pc} literal simple path lifts, {cc} literal simple cycle lifts, and 10,658 coupling identities')
