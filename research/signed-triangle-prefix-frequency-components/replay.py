from bisect import bisect_left
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random
from topology_ref import edge,orient,literal
from dense_ref import chunked

def hybrid(initial,E,Fcut):
    initial={edge(*e):x for e,x in initial.items() if x}
    E=[(edge(u,v),x) for u,v,x in E]
    nE=len(E)
    Q=Counter(e for e,x in E)
    S=set(initial)|set(Q)
    V={x for e in S for x in e}
    parent={v:v for v in V}
    def find(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]];v=parent[v]
        return v
    for (u,v),f in Q.items():
        if f>Fcut:parent[find(u)]=find(v)
    g={v:find(v) for v in V}
    assert all(g[u]==g[v] or f<=Fcut for (u,v),f in Q.items())
    crossing={e for e in S if g[e[0]]!=g[e[1]]}
    interior=S-crossing
    out,inb,c=orient(crossing,V)
    internal_initial=defaultdict(dict);internal_events=defaultdict(list)
    for (u,v),x in initial.items():
        if g[u]==g[v]:internal_initial[g[u]][u,v]=x
    ind=defaultdict(list);pref={e:[initial.get(e,0)] for e in Q}
    result=[0]*nE
    for i,((u,v),x) in enumerate(E):
        e=u,v;ind[e].append(i);pref[e].append(pref[e][-1]+x)
        if g[u]==g[v]:internal_events[g[u]].append((i,u,v,x))
    members=defaultdict(list)
    for v in sorted(V):members[g[v]].append(v)
    chunks=snap=0
    for G,ee in internal_events.items():
        key={v:i for i,v in enumerate(members[G])}
        a={(key[u],key[v]):x for (u,v),x in internal_initial[G].items()}
        edits=[(key[u],key[v],x) for i,u,v,x in ee]
        deltas,info=chunked(len(key),a,edits,b=5,s=2,threshold=6)
        chunks+=info['chunks'];snap+=info['rows']
        for (i,u,v,x),a0 in zip(ee,deltas):result[i]=a0
    diff={e:[0]*(len(ts)+1) for e,ts in ind.items()}
    modes=set(); emitted=set(); cohot=0
    def emit(vertices,kind):
        nonlocal cohot
        tri=tuple(sorted(vertices))
        assert tri not in emitted
        emitted.add(tri);modes.add(kind)
        ee=list(combinations(tri,2));mut=[e for e in ee if e in Q]
        if not mut:return
        assert sum(Q[e]>Fcut for e in mut)<=1
        cohot+=sum(Q[e] for e in mut)-max(Q[e] for e in mut)
        for e in mut:
            ts=ind[e];others=[f for f in ee if f!=e]
            r=sum(Q[f] for f in others)
            def prod(i):
                a,b=(pref[f][bisect_left(ind[f],i)] if f in Q else initial[f] for f in others)
                return a*b
            def update(j,k,x):
                diff[e][j]+=x;diff[e][k]-=x
            if len(ts)<=r+1:
                for j,i in enumerate(ts):update(j,j+1,prod(i))
            else:
                cuts=sorted(i for f in others if f in Q for i in ind[f])
                for l,h in zip([0]+[i+1 for i in cuts],cuts+[nE]):
                    if l>h:continue
                    j,k=bisect_left(ts,l),bisect_left(ts,h+1)
                    if j<k:update(j,k,prod(l))
    for w in V:
        for u,v in combinations(out[w],2):
            e=edge(u,v)
            if e in crossing:emit((u,v,w),'3-cross')
            if e in interior:emit((u,v,w),'2-out')
        for u in inb[w]:
            for v in out[w]:
                if edge(u,v) in interior:emit((u,v,w),'in-out')
    for u,v in interior:
        for w in out[u]&out[v]:emit((u,v,w),'2-in')
    expected={tri for tri in combinations(sorted(V),3) if len({g[u] for u in tri})>=2
              and all(e in S for e in combinations(tri,2))}
    assert emitted==expected and cohot<=2*Fcut*len(emitted)
    for e,ts in ind.items():
        c0=0
        for j,i in enumerate(ts):
            c0+=diff[e][j];result[i]+=E[i][1]*c0
        assert c0+diff[e][-1]==0
    return result,(modes,chunks,snap,len(members),cohot)

def round_matching(n):
    assert n%2==0
    row=list(range(n))
    for _ in range(n-1):
        yield [edge(row[i],row[n-1-i]) for i in range(n//2)]
        row=[row[0],row[-1],*row[1:-1]]
def hostile_symbolic_replay(g=4,n=8):
    start={(i*n+u,i*n+v):F(1) for i in range(g) for u,v in combinations(range(n),2)}
    E=[]
    for r in range(2):
        for matching in round_matching(n):
            for i in range(g):
                E.extend((i*n+u,i*n+v,F(1+r,3)) for u,v in matching)
    E.extend(((i+1)*n-1,(i+1)*n,F(-2,5)) for i in range(g-1))
    got,st=hybrid(start,E,1)
    assert got==literal(start,E) and st[3]==g and st[1]>g
    core=g*n*(n-1)
    k=g*n//2
    for i in range(core):
        for b in [1,min(3,core-i),min(k,core-i)]:
            touched={x for u,v,d in E[i:i+b] for x in [u,v]}
            assert len(touched)>=b
    assert st[-1]==0
def random_cases():
    rng=Random(8273654);modes=set();snap=0
    for _ in range(160):
        n=rng.randrange(4,12)
        pairs=list(combinations(range(n),2))
        def val():return F(rng.randrange(-4,5),rng.randrange(1,7))
        A={e:val() for e in pairs if rng.random()<.66}
        Q=[e for e in pairs if rng.random()<.41] or pairs[:1]
        E=[(*rng.choice(Q),val()) for _ in range(rng.randrange(4,39))]
        u,v,d=E[0];E[1]=u,v,-d;E[2]=u,v,F(0)
        Fcut=rng.randrange(0,7)
        got,st=hybrid(A,E,Fcut)
        assert got==literal(A,E)
        modes.update(st[0]);snap+=st[2]
    assert modes=={'2-out','2-in','in-out','3-cross'} and snap>0,modes
if __name__=='__main__':
    random_cases();hostile_symbolic_replay()
    print('PASS 160 exact signed hybrid cases, all crossing branches, dense oracle spill, hostile global matching rounds')
