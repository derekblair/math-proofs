from functools import cache
from itertools import combinations, product, permutations
from collections import deque

def canonical(a,b):
    return tuple(sorted((a,b)))

def gadget():
    f=set()
    for t in ((1,4,6),(3,5,7)):
        f.update(combinations(t,2))
    f.update(((0,2),(2,8)))
    o=[[] for _ in range(9)]
    for i in range(8): o[i].append(i+1)
    for a,b in sorted(f):
        o[a].append(b);o[b].append(a)
    for i in (0,8):o[i].append(9)
    return f,o

def local():
    _,opts=gadget()
    degok=0; ok=[]
    for row in product(*opts):
        deg=[row.count(i) for i in range(9)]
        if deg[0]>1 or deg[8]>1 or any(deg[i]!=1 for i in range(1,8)):
            continue
        degok+=1
        def advance(i):
            for _ in range(9):
                i=row[i] if i<9 else 9
            return i
        if all(advance(i)==9 for i in range(9)):
            ok.append(row)
    assert degok==61 and ok==[tuple(range(1,10))]
    print('Local catalogue: 13122 assignments, 61 degree-valid, unique acyclic assignment.')
    E=gadget()[0]|{(i,i+1) for i in range(8)}
    paths=[p for p in permutations(range(1,8)) if
            all(canonical(x,y) in E for x,y in zip((0,)+p,p+(8,)))]
    assert len(paths)==15
    print('There are exactly 15 undirected spanning paths in the block from left to right.')


def make(r,paired):
    n=9*r; f=set()
    for j in range(r):
        offset=9*j
        f.update((a+offset,b+offset) for a,b in gadget()[0])
        if not paired:f.add((offset,offset+8))
    if paired:
        assert r%2==0
        m=r//2
        for j in range(m):
            f.add((9*j,9*(j+m)))
            f.add((9*j+8,9*(j+m)+8))
    c=[(i,(i+1)%n) for i in range(n)]
    uc={canonical(a,b) for a,b in c}
    assert not(f&uc) and all(a<b for a,b in f)
    assert all(sum(i in e for e in f)==2 for i in range(n))
    ug=f|uc
    assert all(sum(i in e for e in ug)==4 for i in range(n))
    w=[0,1,2,3,4,6,5,7,8]+list(range(9,n))
    assert set(w)==set(range(n))
    assert all(canonical(a,b) in ug for a,b in zip(w,w[1:]+w[:1]))
    assert {canonical(a,b) for a,b in zip(w,w[1:]+w[:1])}!=uc
    D=[[] for i in range(n)]
    for a,b in c:D[a].append(b)
    for a,b in f:D[a].append(b);D[b].append(a)
    return n,ug,D

def hamilton_count(n,D):
    @cache
    def ways(last,seen):
        if seen==(1<<n)-1:
            return int(0 in D[last])
        return sum(ways(q,seen|(1<<q)) for q in D[last] if not (seen>>q&1))
    z=ways(0,1)
    rec=ways.cache_info().currsize
    ways.cache_clear()
    return z,rec

def edge_conn(n,edges):
    goal=4
    d=[[] for _ in range(n)]
    for i,j in edges:d[i].append(j);d[j].append(i)
    for sink in range(1,n):
        c={(i,j):1 for i in range(n) for j in d[i]}
        f=0
        while f<goal:
            parents={0:-1}
            q=deque([0])
            while q and sink not in parents:
                i=q.popleft()
                for j in d[i]:
                    if j not in parents and c[i,j]>0:parents[j]=i;q.append(j)
            if sink not in parents:break
            v=sink
            while v!=0:
                u=parents[v]
                c[u,v]-=1;c[v,u]+=1;v=u
            f+=1
        goal=min(goal,f)
    return goal

if __name__=='__main__':
    local()
    for r,paired in [(2,False),(3,False),(2,True),(4,True),(6,True),(8,True)]:
        n,G,D=make(r,paired)
        connectivity=edge_conn(n,G)
        assert connectivity==(4 if paired else 2)
        if n<=36:
            N,states=hamilton_count(n,D);assert N==1
            print(f'{n} vertices, paired={paired}: edge connectivity {connectivity}, one directed Hamilton cycle; {states} exact DP states.')
        else:
            print(f'{n} vertices, paired={paired}: edge connectivity {connectivity}, exact second undirected witness.')
