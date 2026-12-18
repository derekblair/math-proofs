"""Independent literal enumeration of physical core colourings by their endpoints."""
from collections import defaultdict
from functools import cache
from random import Random
from itertools import permutations
from mask_gate import aggregate_spectrum, gate, sumset, XOR
from transfer import eval_word,FULL,HUES

def tree(seed,n):
    rng=Random(seed)
    E=[(0,n),(1,n),(2,n)]
    for j,v in enumerate(range(3,n),start=n+1):
        k=rng.randrange(len(E));a,b=E[k]
        E[k:k+1]=[(a,j),(b,j),(v,j)]
    return E

def independent(n,edges,rare=None,tags=None):
    adj=defaultdict(list)
    ordinary={}
    endpoint=[]
    next_v=2*n-2
    for a,b,w in edges:
        path=[a]
        for f in w:
            middle, leaf=next_v,next_v+1
            next_v+=2
            ordinary[leaf]=(f=='1')
            adj[middle].append(leaf);adj[leaf].append(middle)
            path.append(middle)
        path.append(b)
        for x,y in zip(path,path[1:]):
            adj[x].append(y);adj[y].append(x)
        endpoint.extend([(path[0],path[1]),(path[-2],path[-1])])
    L=defaultdict(set)
    c={}
    @cache
    def full(word):
        span={0}
        for (i,(u,v)),h in zip(sorted(tags.items()),word):
            a=(((h<<(2*u))^(h<<(2*v)))&255)
            span.update(a^b for b in tuple(span))
        return len(span)==256
    def descend(items,theta,tagHue):
        if not items:
            if tags is not None:
                H=tuple(c[(min(u,adj[u][0]),max(u,adj[u][0]))] for u in sorted(tags))
                if not full(H):return
            E=tuple(c[min(a,b),max(a,b)] for a,b in endpoint)
            if rare is None:L[E].add(theta)
            else:L[E].update(theta^d for d in HUES if d!=tagHue)
            return
        (u,p,h),*rest=items
        if u<n or u in ordinary:
            descend(rest,theta^(h if ordinary.get(u,False) else 0),
                    h if u==rare else tagHue)
            return
        a,b=(v for v in adj[u] if v!=p)
        for j in HUES:
            if j==h:continue
            q=h^j
            c[min(u,a),max(u,a)]=j;c[min(u,b),max(u,b)]=q
            descend([(a,u,j),(b,u,q),*rest],theta,tagHue)
    for h in permutations(HUES):
        for a,k in zip(adj[n],h):
            c[(min(n,a),max(n,a))]=k
        descend([(a,n,k) for a,k in zip(adj[n],h)],0,None)
    return frozenset(sum(1<<x for x in S) for S in L.values())

def tests():
    for seed in range(220):
        rng=Random(29+seed)
        n=3+seed%4
        E=tree(seed,n)
        W=['']*len(E)
        for _ in range(seed%6):
            W[rng.randrange(len(E))]+=str(rng.randrange(2))
        T=[(*edge,w) for edge,w in zip(E,W)]
        for r in (None,seed%n):
            assert aggregate_spectrum(n,T,r)==independent(n,T,r),(n,T,r)
    # Two strictly partial four-run shafts can have no deficient aggregate.
    E=tree(153,10)
    def model(W):return [(*e,w) for e,w in zip(E,W)]
    assert eval_word('0101')[0]!=FULL and eval_word('1010')[0]!=FULL
    assert gate(10,model(['0101','1010']+['']*15))
    assert not gate(10,model(['0101']+['']*16))
    # Both partial palettes at a shared port together exhaust F4.
    ids=[i for i,(a,b) in enumerate(E) if 10 in (a,b)]
    W=['']*17
    for i in ids[:2]:W[i]='0110'
    assert gate(10,model(W))
    # Physical robust isolated rare control: four rare singleton shaft leaves
    # on four distinct pendant edges (each has its own path to its tag).
    W=['']*17; k=0
    for i,(a,b) in enumerate(E):
        if min(a,b)<10 and k<4:W[i]='1';k+=1
    B=aggregate_spectrum(10,model(W))
    assert k==4 and B and all(m.bit_count()==1 for m in B)
    print('440 independent expanded-tree palette comparisons; two strict distributed positives')
    print('robust isolated four-singleton negative for the sufficient gate only',sorted(B))

if __name__=='__main__':
    tests()

def pendant_controls():
    from mask_gate import literal_pendant, constrained_rare
    from itertools import product
    for l in range(9):
        for W in product('01',repeat=l):
            w=''.join(W);p=literal_pendant(w)
            if l==0:want=tuple(sum(1<<x for x in HUES if x!=h) for h in HUES)
            elif '1' not in w:want=(14,)*3
            elif '0' not in w:want=tuple(15^(1<<h) for h in HUES)
            else:want=(15,)*3
            assert p==want
    print('511 direct rare-pendant word states, four stable profile types')

if __name__=='__main__':pendant_controls()

def guided_controls():
    from guided import guided
    from functools import reduce
    from itertools import combinations
    P=list(combinations(range(5),2))
    E=tree(153,10)
    lit=['']*17
    for j,i in enumerate(k for k,(a,b) in enumerate(E) if min(a,b)<10):
        if j==4:break
        lit[i]='1'
    tests=[
        (dict(enumerate(P)),None,lit),
        (dict(enumerate(P[1:])),9,['']*17),
        (dict(enumerate(P[1:])),9,['1','0','1']+['']*14),
        (dict(enumerate(P)),None,['1','1']+['']*15),
    ]
    for G,r,words in tests:
        W=[(*e,w) for e,w in zip(E,words)]
        direct=reduce(int.__or__,independent(10,W,r,G),0)
        assert direct==guided(10,W,G,r)
    print('four complete independent rank-guided palette checks, no extra pin assumptions')

if __name__=='__main__':guided_controls()
