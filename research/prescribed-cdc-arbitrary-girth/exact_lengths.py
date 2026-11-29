"""Independent small arbitrary-length realization and rewire control."""
from collections import Counter, deque
from random import Random

def edge(a,b):
    return (min(a,b),max(a,b))

def close_walk(d,r,L):
    q=L-r*(d+5)
    b=q%2
    a=(q-3*b)//2
    assert a>=0
    walk=list(range(d))*r + [0,1]*(r+a) + [0,1,2]*(r+b)
    assert len(walk)==L
    return walk

def build(r,lengths):
    marks=5
    ports=[(0,0),(0,1),*enumerate((2,3,4,0,2,3,4,1)*2,1),(17,0),(17,1)]
    original=[[] for _ in range(marks)]
    for i,(_,a) in enumerate(ports):
        original[a].append(i)
    labels=[original[j] for j in range(marks)]
    walks=[[labs[x] for x in close_walk(len(labs),r,L)]
           for L,labs in zip(lengths,labels,strict=True)]
    count=Counter(i for w in walks for i in w)
    T=[(i,i+1) for i in range(17)]
    nxt=18
    who={}
    def gadget(parent,i,k):
        nonlocal nxt
        me=nxt
        nxt+=1
        T.append((parent,me))
        if k==1:
            who[me]=i
            return [me]
        return gadget(me,i,k//2)+gadget(me,i,k-k//2)
    pools=[deque(gadget(u,i,count[i])) for i,(u,a) in enumerate(ports)]
    cycles=[[pools[i].popleft() for i in w] for w in walks]
    return nxt,T,who,cycles,ports

def ball(A,d,u):
    dep={u:0}
    q=deque([u])
    while q:
        v=q.popleft()
        if dep[v]>=d:
            continue
        for w in A[v]:
            if w not in dep:
                dep[w]=dep[v]+1
                q.append(w)
    return dep

def small_cycle(A,u,v,ell):
    # Test whether S edge directed u→v belongs to a circuit of length ≤ell.
    q=deque([u])
    dep={u:0}
    while q:
        a=q.popleft()
        if dep[a]>=ell-1:
            continue
        for b in A[a]:
            if a==u and b==v:
                continue
            if b==v:
                return True
            if b not in dep:
                dep[b]=dep[a]+1
                q.append(b)
    return False

def traverse(succ,u):
    order=[u]
    v=succ[u]
    while v!=u:
        order.append(v)
        v=succ[v]
    return order

def terminal_check(T,ports,who,n):
    children=[[] for _ in range(n)]
    for u,v in T:
        children[u].append(v)
    assert sorted(v for us in children for v in us)==list(range(1,n))
    for split in range(1,16): # branch mark 4 fixed outside; symmetric complements
        cost=[]
        for v in reversed(range(n)):
            if v in who:
                a=ports[who[v]][1]
                side=(split>>a)&1
                cost.append(None)
                cost[-1]=(100000,0) if side else (0,100000)
            else:
                cost.append(tuple(sum(min(cost[n-1-u][c],cost[n-1-u][1-c]+1) for u in children[v]) for c in (0,1)))
        assert min(cost[-1])>=4

def control(lengths,goal,r):
    n,T,who,cycles,ports=build(r,lengths)
    A=[set() for _ in range(n)]
    S={u:v for c in cycles for u,v in zip(c,c[1:]+c[:1])}
    for u,v in T+list(S.items()):
        assert v not in A[u] and u!=v
        A[u].add(v)
        A[v].add(u)
    starts=[c[0] for c in cycles]
    initial=Counter((who[u],who[v]) for u,v in S.items())
    assert min(initial.values())>=r and all(i!=j for i,j in initial)
    G=Random(588631+sum(lengths))
    swaps=Counter()
    start_girth=next(k for k in range(3,goal+1) if any(small_cycle(A,u,v,k) for u,v in S.items()))
    for ell in range(start_girth,goal):
        for a in S:
            b=S[a]
            if not small_cycle(A,a,b,ell):
                continue
            bad=(a,b)
            typ=who[a],who[b]
            same=[(u,v) for u,v in S.items() if (who[u],who[v])==typ and u!=a]
            G.shuffle(same)
            close=set(ball(A,ell-1,a))|set(ball(A,ell-1,b))
            cand=[(u,v) for u,v in same if u not in close and v not in close]
            pair=None
            for u,v in cand:
                near=set(ball(A,ell-1,u))|set(ball(A,ell-1,v))
                w=next(((g,h) for g,h in cand if g not in near and h not in near),None)
                if w is not None:
                    pair=[(u,v),w]
                    break
            assert pair is not None,(ell,bad,len(cand))
            chosen={a,pair[0][0],pair[1][0]}
            order=[u for u in traverse(S,a) if u in chosen]
            assert len(order)==3
            old=[S[u] for u in order]
            for u,v in zip(order,old,strict=True):
                A[u].remove(v);A[v].remove(u)
            for u,v in zip(order,old[1:]+old[:1],strict=True):
                assert v not in A[u]
                A[u].add(v); A[v].add(u);S[u]=v
            swaps[ell]+=1
    # Check the exact target lower bound without trusting the switching scan.
    # For every graph edge remove it and independently BFS for distances <goal.
    qedges={edge(u,v) for u,U in enumerate(A) for v in U}
    actual=100
    for u,v in qedges:
        q=deque([u]); dep={u:0}
        while q:
            a=q.popleft()
            if dep[a]>=goal:
                continue
            for b in A[a]:
                if edge(a,b)==(u,v) or b in dep:
                    continue
                dep[b]=dep[a]+1
                q.append(b)
        if v in dep:
            actual=min(actual,dep[v]+1)
    assert actual>=goal
    assert [len(traverse(S,u)) for u in starts]==lengths
    assert Counter((who[u],who[v]) for u,v in S.items())==initial
    assert len(qedges)*2==3*n and all(len(U)==3 for U in A)
    terminal_check(T,ports,who,n)
    # Any two-S-edge cut of size <=3 is checked on its single T edge.
    cs=[[] for _ in range(n)]
    for u,v in T:
        cs[u].append(v)
    cuts=0
    for u,v in T:
        U={v}; q=[v]
        for a in q:
            for b in cs[a]:
                U.add(b); q.append(b)
        count=sum((a in U)!=(b in U) for a,b in S.items())
        if count==2:
            assert min(len(U),n-len(U))==1
            cuts+=1
    print(f'{lengths} | order {n} | girth {start_girth}→{actual} | switches {dict(swaps)} | {cuts} singleton splits')
if __name__=='__main__':
    control([731,734,737,740,744],8,80)
    control([1103,1107,1108,1111,1115],9,120)
