from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as F
from heapq import heapify,heappop,heappush
from itertools import combinations
from random import Random
def edge(a,b):
    return min(a,b),max(a,b)
def orient(Q,verts):
    nbr={v:set() for v in verts}
    for u,v in Q:
        nbr[u].add(v); nbr[v].add(u)
    heap=[(len(s),v) for v,s in nbr.items()];heapify(heap)
    gone=set(); out={}; inbound={v:[] for v in verts};d=0
    while heap:
        k,u=heappop(heap)
        if u in gone or k!=len(nbr[u]):continue
        d=max(d,k);gone.add(u);out[u]=set(nbr[u])
        for v in nbr[u]:
            inbound[v].append(u)
            nbr[v].remove(u);heappush(heap,(len(nbr[v]),v))
    return out,inbound,d
def solve(init,events):
    init={edge(*e):a for e,a in init.items() if a}
    events=[(edge(u,v),d) for u,v,d in events]
    occ=defaultdict(list)
    for i,(e,d) in enumerate(events):occ[e].append(i)
    Q=set(occ)
    fixed={e:a for e,a in init.items() if e not in Q}
    verts={u for e in (Q|set(fixed)) for u in e}
    out,inb,d=orient(Q,verts)
    adj={u:{} for u in verts}
    for (u,v),x in fixed.items(): adj[u][v]=adj[v][u]=x
    dif={e:[0]*(len(times)+1) for e,times in occ.items()}
    pref={e:[init.get(e,0)] for e in Q}
    for e,delta in events:pref[e].append(pref[e][-1]+delta)
    for u in verts:
        for v in out[u]:
            e=edge(u,v);c=sum(x*adj[v].get(w,0) for w,x in adj[u].items())
            dif[e][0]+=c;dif[e][-1]-=c
    emitted=set();types=defaultdict(int);load=0;actual=0
    def handle(uvz,kind):
        nonlocal load,actual
        key=tuple(sorted(uvz))
        assert key not in emitted
        emitted.add(key);types[kind]+=1
        tri=[edge(u,v) for u,v in combinations(key,2)]
        es=[e for e in tri if e in Q]
        fr=[len(occ[e]) for e in es]
        load+=sum(fr)-max(fr)
        for target in es:
            others=[e for e in tri if e!=target]
            ts=occ[target]
            s=sum(len(occ[e]) for e in others if e in Q)
            def val(e,i):
                return pref[e][bisect_left(occ[e],i)] if e in Q else fixed[e]
            def rng(a,b,c):
                dif[target][a]+=c;dif[target][b]-=c
            if len(ts)<=s+1:
                for j,i in enumerate(ts):rng(j,j+1,val(others[0],i)*val(others[1],i))
                actual+=len(ts)
            else:
                breaks=sorted(i for e in others if e in Q for i in occ[e])
                starts=[0]+[i+1 for i in breaks]
                ends=breaks+[len(events)]
                for l,r in zip(starts,ends):
                    if l<=r:
                        a,b=bisect_left(ts,l),bisect_left(ts,r+1)
                        if a<b:rng(a,b,val(others[0],l)*val(others[1],l))
                actual+=s+1
    for w in verts:
        for u,v in combinations(out[w],2):
            e=edge(u,v)
            if e in fixed:handle((u,v,w),"two-out")
            if e in Q:handle((u,v,w),"all-mut")
        for u in inb[w]:
            for v in out[w]:
                if edge(u,v) in fixed:handle((u,v,w),"in-out")
    for u,v in fixed:
        # Materialization of Python intersection is reference only; <= d membership probes.
        for w in out[u]&out[v]:handle((u,v,w),"two-in")
    assert actual<=3*load
    result=[0]*len(events)
    for e,times in occ.items():
        c=0
        for j,i in enumerate(times):
            c+=dif[e][j];result[i]=events[i][1]*c
        assert c+dif[e][-1]==0
    expected={t for t in combinations(sorted(verts),3)
              if all(e in Q or e in fixed for e in combinations(t,2))
              and sum(e in Q for e in combinations(t,2))>=2}
    assert emitted==expected
    return result,d,load,dict(types)
def literal(init,events):
    A={edge(*e):a for e,a in init.items()}
    verts={u for e in A for u in e}|{x for u,v,d in events for x in (u,v)}
    def tc():
        return sum(A.get((u,v),0)*A.get((v,w),0)*A.get((u,w),0)
                   for u,v,w in combinations(sorted(verts),3))
    result=[];old=tc()
    for u,v,d in events:
        e=edge(u,v);A[e]=A.get(e,0)+d
        new=tc();result.append(new-old);old=new
    return result
def random_cases():
    rng=Random(95923804);seen=set()
    for _ in range(260):
        n=rng.randrange(2,11);pairs=list(combinations(range(n),2))
        A={e:F(rng.randrange(-4,5),rng.randrange(1,7)) for e in pairs if rng.random()<.65}
        Q=[e for e in pairs if rng.random()<.47] or pairs[:1]
        E=[(*rng.choice(Q),F(rng.randrange(-3,4),rng.randrange(1,7)))
           for _ in range(rng.randrange(1,57))]
        if len(E)>2:
            u,v,d=E[0];E[1]=u,v,-d;E[2]=u,v,F(0)
        got,d,load,types=solve(A,E)
        seen.update(types)
        assert got==literal(A,E)
    assert seen=={'two-out','in-out','two-in','all-mut'},seen
def hot_path():
    n=14
    A={(u,v):F(((-1)**(u+v))*(1+u),1+v)
       for u,v in combinations(range(n),2) if (u+3*v)%11}
    A[0,1]=F(0)
    E=[]
    for r in range(29):
        E.extend((u,u+1,F((-1)**r,3)) for u in range(0,n-1,2))
        if 2*r+2<n:E.append((2*r+1,2*r+2,F(-2,7)))
    got,d,load,types=solve(A,E)
    assert d==1 and load<n and got==literal(A,E)
def hostile():
    n=13
    E=[(u,v,F(1)) for u,v in combinations(range(n),2)]
    got,d,load,types=solve({},E)
    assert d==n-1 and load==2*(n*(n-1)*(n-2)//6)
    assert got==literal({},E)
if __name__=='__main__':
    random_cases();hot_path();hostile()
    print('PASS 260 exact signed cases, all orientation branches, many hot repeats and dense adverse charge')
