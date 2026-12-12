import itertools
from random import Random

def dot(a,b): return (a&b).bit_count()&1

def lift(tree, circuits, f):
    """Translations reduced by global gauge; all equations retain marked owners."""
    V=set(itertools.chain.from_iterable(tree))
    owner={v:i for i,c in enumerate(circuits) for v in c}
    internal=sorted(V-owner.keys())
    cycle_previous={v:f[tuple(sorted((v,c[j-1])))] for c in circuits for j,v in enumerate(c)}
    index={v:i+len(circuits) for i,v in enumerate(internal)} | owner
    n=len(internal)+len(circuits)
    nei={v:[] for v in V}
    for a,b in tree: nei[a].append(b); nei[b].append(a)
    offset={(v,w):0 for v in V for w in nei[v]}
    for v,wlist in nei.items():
        if len(wlist)==1: offset[v,wlist[0]]=cycle_previous[v]
        else:
            a,b,c=sorted(wlist)
            offset[v,b]=f[tuple(sorted((v,a)))]
    mat=[]
    for a,b in tree:
        edge=tuple(sorted((a,b)))
        d=offset[a,b]^offset[b,a]
        for h in range(1,8):
            if not dot(h,f[edge]):
                v=(h<<(3*index[a]))^(h<<(3*index[b]))
                mat.append((v,dot(h,d)))
    pivots={}
    for i,(v,b) in enumerate(mat):
        prov=1<<i
        while v:
            x=v.bit_length()-1
            if x not in pivots:
                pivots[x]=(v,b,prov)
                break
            z,t,a=pivots[x]
            v^=z;b^=t;prov^=a
        if not v and b:
            assert all(0<=j<len(mat) for j in range(prov.bit_length()))
            w=t=0
            for j,(p,q) in enumerate(mat):
                if (prov>>j)&1: w^=p;t^=q
            assert (w,t)==(0,1)
            return False,tuple(j for j in range(len(mat)) if (prov>>j)&1)
    return True,len(pivots)

def flow(tree,circuits,words):
    f={}
    for c,w in zip(circuits,words):
        for i,x in enumerate(c): f[tuple(sorted((x,c[(i+1)%len(c)])))]=w[i]
    n={v:[] for p in tree for v in p}
    demand={v:0 for v in n}
    for (a,b),v in f.items(): demand[a]^=v; demand[b]^=v
    for a,b in tree: n[a].append(b); n[b].append(a)
    def dfs(v,pa):
        s=demand[v]
        for u in n[v]:
            if u==pa: continue
            x=dfs(u,v)
            f[tuple(sorted((u,v)))]=x
            s^=x
        return s
    assert dfs(min(n),None)==0
    return f if min(f.values()) else None

def cater(n):
    ns=n-2
    T=[(i,i+1) for i in range(ns-1)];v=ns
    for i in range(ns):
        count=3-len([p for p in T if i in p])
        for _ in range(count): T.append((i,v));v+=1
    assert v==2*n-2
    return T,tuple(range(ns,v))

T,C=cater(4); C=(2,4,3,5)
good=bad=0; example=None
for w in itertools.product(range(1,8),repeat=4):
    f=flow(T,[C],[w])
    if f is None: continue
    yes,cert=lift(T,[C],f)
    if yes and example is None: example=w,f,cert
    good+=yes
    bad+=not yes
print('supporting',good,'obstructed',bad,'first',example)
f=example[1]; adj={v:[] for p in T for v in p}
for a,b in T: adj[a].append(b); adj[b].append(a)
vcol={v:f[tuple(sorted((v,C[j-1])))] for j,v in enumerate(C)}
g={(v,u):0 for v in adj for u in adj[v]}
for v in adj:
    a=sorted(adj[v])
    if len(a)==1: g[v,a[0]]=vcol[v]
    else: g[v,a[1]]=f[tuple(sorted((v,a[0])))]
for t,s in itertools.product(range(8),repeat=2):
    col=[t,s,0,0,0,0]
    diffs=[col[a]^col[b]^g[a,b]^g[b,a] for a,b in T]
    if all(z in (0,f[tuple(sorted((a,b)))]) for (a,b),z in zip(T,diffs)):
        print('positive translation',col,'T',T,'eps',[bool(z) for z in diffs]);break
# Independent exact completion: generate actual sets on edges (not projections).
# Same chosen outer label is 0 by global translation; enumerate both other bases.
def physical_lift(T,C,F):
    CEs={tuple(sorted((C[j-1],v))) for j,v in enumerate(C)}
    V=range(6); adj={v:[] for v in V}
    for a,b in F: adj[a].append(b); adj[b].append(a)
    def options(v):
        a,b,c=sorted(adj[v]); tri=[]
        for s in range(8):
            pair={a:frozenset((s,s^F[tuple(sorted((v,a)))])),
                  b:frozenset((s^F[tuple(sorted((v,a)))],s^F[tuple(sorted((v,c)))])),
                  c:frozenset((s,s^F[tuple(sorted((v,c)))]))}
            if all(0 in pair[u] for u in (a,b,c) if tuple(sorted((v,u))) in CEs):
                tri.append(pair)
        return tri
    for choice in itertools.product(*map(options,V)):
        if all(choice[a][b]==choice[b][a] for a,b in F): return True
    return False
counts=[0,0]
for w in itertools.product(range(1,8),repeat=4):
    ff=flow(T,[C],[w])
    if ff is None: continue
    yn=physical_lift(T,C,ff)
    assert yn==lift(T,[C],ff)[0],w
    counts[yn]+=1
assert counts==[672,420]
print('Direct labeled edge-set replay agrees on all 1092 flows.')
