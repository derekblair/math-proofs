from collections import deque
from itertools import combinations, permutations, product

def edge(a, b): return tuple(sorted((a, b)))

def adjlist(edges):
    out = {}
    for a, b in edges:
        out.setdefault(a, []).append(b)
        out.setdefault(b, []).append(a)
    return out

def path(t, a, b):
    parent = {a: None}
    q = deque([a])
    while q:
        v = q.popleft()
        if v == b:
            p = []
            while v is not None: p.append(v); v = parent[v]
            return p[::-1]
        for w in t[v]:
            if w not in parent: parent[w] = v; q.append(w)
    raise ValueError('disconnected tree')

def split(t, x, y):
    q, out = [x], {x, y}
    while q:
        for w in t[q.pop()]:
            if w not in out: out.add(w); q.append(w)
    return out - {y}

def crossing(t, T, C):
    for x,y in T:
        S = split(t,x,y)
        mask = [v in S for v in C]
        for i,j,k,l in combinations(range(len(C)),4):
            if mask[i] == mask[k] != mask[j] == mask[l]:
                a,b,c,d = C[i],C[j],C[k],C[l]
                arc = C[l:] + C[:j+1]
                P,Q = path(t,a,c), path(t,b,d)
                assert set(P).isdisjoint(Q)
                return P, {edge(u,v) for seq in (Q,arc) for u,v in zip(seq,seq[1:])}
    return None

def ribbon_orders(t):
    leaves = [v for v, nb in t.items() if len(nb) == 1]
    small = min(leaves)
    internal = [v for v, nb in t.items() if len(nb) == 3]
    for flags in product((False,True), repeat=len(internal)):
        flip = dict(zip(internal,flags))
        def dfs(v,p):
            if len(t[v])==1 and p is not None: yield v; return
            opts = t[v]
            if p is not None:
                i = opts.index(p)
                opts = opts[i+1:] + opts[:i]
            if flip.get(v): opts = opts[::-1]
            for w in opts: yield from dfs(w,v)
        L = tuple(dfs(small,None))
        yield (small,)+min(L,L[::-1])

def proper3(edges):
    A = adjlist(edges)
    avail={v:7 for v in A}
    todo=set(edges); out={}
    def search():
        if not todo: return dict(out)
        e=min(todo,key=lambda p:(avail[p[0]]&avail[p[1]]).bit_count())
        a,b=e; options=avail[a]&avail[b]
        todo.remove(e)
        for k in range(3):
            bit=1<<k
            if bit&options:
                avail[a]^=bit;avail[b]^=bit;out[e]=k+1
                hit=search()
                if hit is not None: return hit
                del out[e];avail[a]^=bit;avail[b]^=bit
        todo.add(e)
        return None
    return search()

def has_lift(T,C,F):
    t=adjlist(T)
    idx={v:i for i,v in enumerate(sorted(v for v in t if len(t[v])==3),1)}
    prev={v:edge(C[i-1],v) for i,v in enumerate(C)}
    offsets={}
    for v,n in t.items():
        n=sorted(n)
        if len(n)==1: offsets[v,n[0]]=F[prev[v]]
        else:
            offsets[v,n[0]]=offsets[v,n[2]]=0
            offsets[v,n[1]]=F[edge(v,n[0])]
    piv={}
    def dot(x,y):return (x&y).bit_count()&1
    for u,v in T:
        d=offsets[u,v]^offsets[v,u]
        for h in range(1,8):
            if dot(h,F[edge(u,v)]): continue
            lhs=(h<<(3*idx.get(u,0)))^(h<<(3*idx.get(v,0)));rhs=dot(h,d)
            while lhs:
                k=lhs.bit_length()-1
                if k not in piv: piv[k]=(lhs,rhs);break
                a,b=piv[k];lhs^=a;rhs^=b
            if not lhs and rhs:return False
    return True

def cater(n):
    m=n-2
    T=[(i,i+1) for i in range(m-1)];v=m
    for i in range(m):
        for _ in range(3-sum(i in e for e in T)): T.append((i,v));v+=1
    assert v==2*n-2
    return T,tuple(range(m,v))

for n in range(4,9):
    T,L=cater(n); t=adjlist(T); compatible=set(ribbon_orders(t))
    p=u=found=0
    for order in permutations(L[1:]):
        if order[0]>order[-1]:continue
        C=L[:1]+order
        r=crossing(t,T,C)
        assert (r is None)==(C in compatible)
        if r is None: p+=1;continue
        E=set(T)|{edge(C[i-1],v) for i,v in enumerate(C)}
        h=proper3(E)
        if h is None: u+=1;continue
        P,D=r
        assert not (D&{edge(a,b) for a,b in zip(P,P[1:])})
        assert all(sum(v in e for e in D) in (0,2) for v in t)
        assert sum(P[0] in e for e in D)==2 and sum(P[-1] in e for e in D)==0
        f={e:h[e]+(4 if e in D else 0) for e in E}
        assert all(f[e] for e in E)
        incidence=adjlist(E)
        assert all((f[edge(v,ns[0])]^f[edge(v,ns[1])]^f[edge(v,ns[2])])==0
                   for v,ns in incidence.items())
        assert not has_lift(T,C,f)
        found+=1
    print(f'{n} leaves: {p} planar orders, {found} colorable obstructions, {u} noncolorable skipped')
