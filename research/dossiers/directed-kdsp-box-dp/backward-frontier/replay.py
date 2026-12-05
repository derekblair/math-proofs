import heapq
import itertools
import random

def supports(n, edges, pairs, with_potentials=False):
    def dist(s, reverse=False):
        a=[[] for _ in range(n)]
        for (u,v),w in edges.items():
            if reverse: u,v=v,u
            a[u].append((v,w))
        d=[float('inf')]*n;d[s]=0;q=[(0,s)]
        while q:
            x,u=heapq.heappop(q)
            if d[u]!=x:continue
            for v,w in a[u]:
                if x+w<d[v]:
                    d[v]=x+w;heapq.heappush(q,(x+w,v))
        return d
    out=[]; pi=[]
    for s,t in pairs:
        x,y=dist(s),dist(t,True)
        out.append({(u,v) for (u,v),w in edges.items()
                    if x[t]<float('inf') and x[u]+w+y[v]==x[t]})
        pi.append({v:x[v] for e in out[-1] for v in e})
    return (out,pi) if with_potentials else out

def solve(n,sup,pairs,order,b=None,total=None):
    k=len(pairs);rank={v:i for i,v in enumerate(order)}
    term={}
    for j,(s,t) in enumerate(pairs):
        entries=[(s,2)] if s==t else [(s,0),(t,1)]
        for v,flag in entries:
            if v in term:
                return None
            term[v]=(j,flag)
    ins=[[[] for _ in range(n)] for _ in pairs]
    outs=[[[] for _ in range(n)] for _ in pairs]
    for j,a in enumerate(sup):
        for u,v in a:
            ins[j][v].append((j,u,v));outs[j][u].append((j,u,v))
    states={frozenset():frozenset()}
    for v in order:
        if v in term:
            j,flag=term[v]
            options=[()] if flag==2 else [(a,) for a in (ins[j][v] if flag else outs[j][v])]
        else:
            options=[()]+[(a,c) for j in range(k) for a in ins[j][v] for c in outs[j][v]]
        new={}
        for active,witness in states.items():
            incident={a for a in active if v in a[1:]}
            for opt in options:
                old={a for a in opt if min(rank[a[1]],rank[a[2]])<rank[v]}
                if old!=incident:continue
                later=set(opt)-old
                nxt=frozenset((set(active)-incident)|later)
                if b is not None and (len(nxt)>k+2*b or sum(rank[y]<rank[x] for _,x,y in nxt)>b):continue
                if total is not None and len(nxt)>total:continue
                new.setdefault(nxt,witness|later)
        states=new
    return states.get(frozenset())

def width(arcs,order):
    rank={v:i for i,v in enumerate(order)}
    return max((sum(rank[v]<=j<rank[u] for _,u,v in arcs)
               for j in range(len(order))), default=0)

def brute(n,sup,pairs,order):
    def options(j,s,t):
        a=[[] for _ in range(n)]
        for u,v in sup[j]:a[u].append(v)
        def walk(u,path):
            if u==t:
                yield set(path),{(j,x,y) for x,y in zip(path,path[1:])}
            else:
                for v in a[u]:
                    assert v not in path
                    yield from walk(v,path+[v])
        return list(walk(s,[s]))
    bs=[]
    for z in itertools.product(*(options(j,s,t) for j,(s,t) in enumerate(pairs))):
        used=set(); arcs=set()
        for vs,es in z:
            if used&vs:break
            used|=vs;arcs|=es
        else:bs.append(width(arcs,order))
    return min(bs,default=None)

def check_witness(sup,pairs,arcs,order,b):
    assert width(arcs,order)<=b
    used=set()
    for j,(s,t) in enumerate(pairs):
        own={(u,v) for label,u,v in arcs if label==j}
        assert own<=sup[j]
        nxt=dict(own);path=[s]
        while path[-1]!=t:
            assert path[-1] in nxt
            path.append(nxt[path[-1]])
            assert path[-1] not in path[:-1]
        assert set(zip(path,path[1:]))==own and not used.intersection(path)
        used.update(path)

def signed_order(n,pi,tolerance):
    k=len(pi)
    at=[[i for i,p in enumerate(pi) if v in p] for v in range(n)]
    for sg in itertools.product((1,-1),repeat=k):
        constraints=[]
        for v,labels in enumerate(at):
            for i,j in itertools.permutations(labels,2):
                constraints.append((j,i,sg[j]*pi[j][v]-sg[i]*pi[i][v]
                                            +tolerance[i]+tolerance[j]))
        theta=[0]*k
        for rep in range(k):
            changed=False
            for j,i,c in constraints:
                if theta[i]>theta[j]+c:
                    theta[i]=theta[j]+c;changed=True
            if not changed:break
        else:
            continue
        h=[]
        for v,labels in enumerate(at):
            x=max((sg[i]*pi[i][v]+theta[i]-tolerance[i] for i in labels),default=0)
            assert all(abs(x-(sg[i]*pi[i][v]+theta[i]))<=tolerance[i] for i in labels)
            h.append(x)
        return sorted(range(n),key=h.__getitem__),sg,theta,h

def aligned_check(n,e,pairs,tolerance):
    sup,pi=supports(n,e,pairs,True)
    if any(s!=t and not es for es,(s,t) in zip(sup,pairs)):
        return False
    result=signed_order(n,pi,tolerance)
    if result is None:
        return False
    order,sg,theta,h=result
    total=sum(2+2*t//min(e[a] for a in es) for t,es in zip(tolerance,sup) if es)
    w=solve(n,sup,pairs,order,total=total)
    optimum=brute(n,sup,pairs,order)
    assert (w is not None)==(optimum is not None)
    if w is not None:check_witness(sup,pairs,w,order,n)
    return True

def rail(N,perturbed=False):
    names=([('a',i) for i in range(N+1)]+[('b',i) for i in range(N+1)]
           +[(s,i) for s in 'hpq' for i in range(N)])
    ids={v:i for i,v in enumerate(names)}
    e={}
    for i in range(N):
        for z in 'hp':
            e[ids['a',i],ids[z,i]]=1
            e[ids[z,i],ids['a',i+1]]=1
        for z in 'hq':
            e[ids['b',i+1],ids[z,i]]=1
            e[ids[z,i],ids['b',i]]=1
    if perturbed:
        e={a:2*N+int(names[a[0]][0]=='b') for a in e}
    level=lambda x:2*names[x][1]+(names[x][0] not in 'ab')
    order=sorted(range(len(names)),key=level)
    pairs=[(ids['a',0],ids['a',N]),(ids['b',N],ids['b',0])]
    return len(names),e,pairs,order,[ids['h',i] for i in range(N)]

def run():
    rng=random.Random(21980)
    trials=0;yes=0;aligned=0
    for n in (6,7,8,9):
        for k in (2,3):
            for _ in range(140):
                pairs=list(zip(range(k),range(k,2*k)))
                e={(u,v):rng.randrange(1,5) for u in range(n) for v in range(n)
                   if u!=v and rng.random()<0.32}
                sup=supports(n,e,pairs)
                order=list(range(n));rng.shuffle(order)
                optimum=brute(n,sup,pairs,order)
                for b in range(4):
                    w=solve(n,sup,pairs,order,b)
                    assert (w is not None)==(optimum is not None and optimum<=b)
                    if w is not None:check_witness(sup,pairs,w,order,b)
                trials+=1;yes+=optimum is not None
                aligned+=aligned_check(n,e,pairs,[rng.randrange(3) for _ in pairs])
    for N in (1,2,5,16,50,100):
        n,e,pairs,order,hubs=rail(N)
        sup=supports(n,e,pairs)
        assert set.union(*sup)==set(e)
        for x,y in zip(hubs,hubs[1:]):
            assert any((x,a) in e and (a,y) in e for a in range(n))
            assert any((y,a) in e and (a,x) in e for a in range(n))
        if N<=5:assert brute(n,sup,pairs,order)==1
        assert solve(n,sup,pairs,order,0) is None
        w=solve(n,sup,pairs,order,1)
        assert w is not None
        check_witness(sup,pairs,w,order,1)
        rank={v:i for i,v in enumerate(order)}
        assert sum(rank[v]<rank[u] for j,u,v in w)==2*N
    for N in (2,5,16,50,100):
        n,e,pairs,order,hubs=rail(N,True)
        sup,pi=supports(n,e,pairs,True)
        assert set.union(*sup)==set(e)
        assert signed_order(n,pi,[0,0]) is None
        tolerance=[0,N]
        aligned_result=signed_order(n,pi,tolerance)
        assert aligned_result is not None
        order=aligned_result[0]
        b=sum(2+2*t//min(e[a] for a in es) for t,es in zip(tolerance,sup) if es)
        w=solve(n,sup,pairs,order,total=b)
        assert w is not None
        check_witness(sup,pairs,w,order,1)
    # Vertex 1 is reserved; its 2-hop route is the unique shortest one.
    # Recomputing distances after removing 1 would incorrectly accept 0→2.
    order=[0,1,2]
    pairs=[(0,2),(1,1)]
    edges={(0,1):1,(1,2):1,(0,2):3}
    sup=supports(3,edges,pairs)
    assert brute(3,sup,pairs,order) is None
    assert solve(3,sup,pairs,order,2) is None
    assert aligned_check(3,edges,pairs,[0,0])
    edges[0,2]=2
    sup=supports(3,edges,pairs)
    w=solve(3,sup,pairs,order,0)
    assert w is not None
    check_witness(sup,pairs,w,order,0)
    assert aligned_check(3,edges,pairs,[0,0])
    assert solve(3,supports(3,edges,[(0,2),(2,2)]),[(0,2),(2,2)],order,2) is None
    assert solve(3,[set()],[(1,1)],order,0)==frozenset()
    print("4 terminal reservation and collision controls")
    print(f"{trials} random graph differentials; {yes} feasible; {aligned} signed-recognized")
    print("6 unit cyclic rails and 5 perturbed signed-alignment rails through 100 stages")
if __name__=='__main__':run()
