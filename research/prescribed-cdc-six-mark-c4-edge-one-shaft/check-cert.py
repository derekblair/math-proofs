import sys,json
from itertools import permutations,combinations
C=[(a,b) for a,b in combinations(range(6),2) if (a,b) not in
   {(0,1),(0,2),(1,3),(2,3),(4,5)}]
perms=[]
cycle=[0,1,3,2]
for start in range(4):
    for slope in (1,-1):
        for extra in (0,1):
            p=[0]*6
            for i in range(4):p[cycle[i]]=cycle[(start+i*slope)%4]
            p[4],p[5]=4+extra,5-extra
            perms.append([C.index(tuple(sorted((p[a],p[b])))) for a,b in C])

def profile(h):
    S={0}
    for (a,b),x in zip(C,h):
        w=((x<<(2*a))^(x<<(2*b)))&1023
        S.update(t^w for t in tuple(S))
    return S

keys=set()
for R in json.load(open(sys.argv[1])):
    E=R['edges'];tag=dict(R['tags']);q=R['long']
    G={u:[] for u in range(18)}
    for a,b in E:G[a].append(b);G[b].append(a)
    assert len(E)==17 and sorted(tag.values())==list(range(10))
    assert all(len(G[u])==(1 if u in tag else 3) for u in G)
    a,b=E[q]
    def mask(u,p,per):
        if u in tag:return 1<<per[tag[u]]
        z=0
        for w in G[u]:
            if w!=p:z|=mask(w,u,per)
        return z
    def small(x):return min(x,x^1023)
    keys.add(min(tuple(sorted(small(mask(u,v,p)) for u,v in E
                             if u not in tag and v not in tag))+
                 (small(mask(a,b,p)),) for p in perms))
    def incoming(u,p,H):
        if u in tag:return {H[tag[u]]}
        v,w=[n for n in G[u] if n!=p]
        return {x^y for x in incoming(v,u,H) for y in incoming(w,u,H) if x!=y}
    def endpoints(H):
        assert len(H)==10 and set(H)<={1,2,3}
        A,B=incoming(a,b,H),incoming(b,a,H)
        assert A and B
        return A,B
    seen=set()
    for i,j,H,Z in R['separating']:
        seen.add((i,j));A,B=endpoints(H)
        S=profile(H)
        dual=sum(x<<(2*i) for i,x in enumerate(Z))
        assert len(S)==512 and Z[5]==0 and Z[i]!=Z[j]
        assert all((t&dual).bit_count()%2==0 for t in S)
    assert seen==set(combinations(range(4),2))
    cover={p:set() for p in permutations(range(4))}
    for H,word in R['length4']:
        assert len(word)==4 and set(word)<={1,2,3}
        A,B=endpoints(H)
        # Verify each pendant hue word really joins the independent half colours.
        def acts(s):
            for t in word:
                s^=t
                if s==0:return False
            return s in B
        assert any(acts(s) for s in A)
        base=0
        for c,(u,v) in zip(H,C):
            x,y=[j for j in (1,2,3) if j!=c][::-1]
            base^=((x<<(2*u))^(y<<(2*v)))&1023
        P=profile(H)
        for p,Z in cover.items():
            d=base
            for x,m in zip(word,p):d^=x<<(2*m)
            Z.update(d^x for x in P)
    assert all(len(Z)==1024 for Z in cover.values())
with open(sys.argv[2]) as f:
    next(f)
    assert keys=={tuple(map(int,l.split())) for l in f}
assert len(keys)==31
print('all 31 affine certificates independently verified by half-tree hue sets and explicit span sums')
