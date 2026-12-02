"""Independent literal Hamilton path counts in three order-17 fixtures."""
from functools import cache
from itertools import pairwise
RED=tuple(range(17))
GREEN_TRIANGLES=((0,2,4),(7,9,11))
THIRDS=((1,5,16,12,6,10,15,8,14,3,13),
        (1,6,16,14,12,5,10,15,8,3,13))
def cyc(C):return {frozenset(e) for e in pairwise(C+C[:1])}
def matching(C,z):
    j=C.index(z)
    L=C[j+1:]+C[:j]
    return {frozenset(e) for e in zip(L[::2],L[1::2])}
def count(E,u,v):
    adj=[{y for y in RED if frozenset((x,y)) in E} for x in RED]
    @cache
    def go(x,U):
        if not U:return int(u in adj[x])
        return sum(go(y,U-{y}) for y in adj[x]&U)
    return go(v,frozenset(RED)-{u,v})
def find_another(E):
    adj=[{y for y in RED if frozenset((x,y)) in E} for x in RED]
    def dfs(P,U):
        if not U:
            return P if 0 in adj[P[-1]] and cyc(P)!=cyc(RED) else None
        for y in sorted(U&adj[P[-1]]):
            s=dfs(P+(y,),U-{y})
            if s is not None:return s
    return dfs((0,),set(RED)-{0})
def fixture(C):
    R=cyc(RED); B=set().union(*(cyc(c) for c in C))
    assert sorted(sum((list(c) for c in C),[]))==list(RED) and not R&B
    color={v:i for i,c in enumerate(C) for v in c}
    assert all(len({color[i],color[(i+1)%17],color[(i+2)%17]})<3 for i in RED)
    cells=[]
    for u,v in pairwise(RED+RED[:1]):
        a,b=color[u],color[v]
        if a==b:continue
        M=matching(C[a],u)|matching(C[b],v)
        z=C[3-a-b]
        ans=[count(R|M|matching(z,w),u,v) for w in z]
        assert all(i%2==1 for i in ans)
        cells.append(((u,v),z,ans))
    A=find_another(R|B)
    assert A is not None and cyc(A)!=R and cyc(A)<=R|B
    return cells,A
if __name__=='__main__':
    third=((0,3,6),(9,11,13,10,14),(1,7,15,4,2,8,16,5,12))
    for C in [*(GREEN_TRIANGLES+(c,) for c in THIRDS),third]:
        cells,A=fixture(C)
        print("cycles",C,"choices",sum(len(h) for _,_,h in cells))
        for (u,v),z,h in cells: print(f"{u}-{v}:".ljust(6), h)
        print("another Hamilton cycle:", A)

def block_profile(G):
    R=tuple(range(len(G)))
    r={frozenset(e) for e in pairwise(R)}
    assert not r & {frozenset(e) for e in pairwise(G)}
    g1={frozenset(e) for e in zip(G[1::2],G[2::2])}
    g2={frozenset(e) for e in zip(G[::2],G[1::2])}
    def routes(E,u,v):
        if not E: return 0
        def go(x,W):
            if not W:return int(x==v)
            if x==v:return 0
            return sum(go(y,W-{y}) for y in W if frozenset((x,y)) in E)
        return go(u,set(R)-{u})
    L=[]
    for g,GP in ((g1,G[0]),(g2,G[-1])):
        L.append([routes(r|g,u,v) for u,v in ((0,R[-1]),(0,GP),(R[-1],GP))])
    assert L==[[1,1,1],[1,1,1]]
    print(len(G),'vertex replacement profiles:',L)
    return L

if __name__=='__main__':
    block_profile((1,3,0,4,2))
    block_profile((1,3,0,4,6,2,5))
