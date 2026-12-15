from collections import defaultdict, Counter
from itertools import product, combinations

def edges(cyc):
    return {tuple(sorted((v,cyc[(i+1)%len(cyc)]))) for i,v in enumerate(cyc)}

def actual_wheel(word):
    k=len(word)
    outer=[]
    next_id=2*k
    for i,L in enumerate(word):
        path=[k+i]
        path.extend(range(next_id,next_id+L-4))
        next_id+=L-4
        path.append(k+(i+1)%k)
        outer.append(path)
    return [edges(list(range(k)))]+[
        edges([i,(i+1)%k]+outer[i][::-1]) for i in range(k)
    ]

def boundary_length(face_edges):
    b=set()
    for e in face_edges:
        b.symmetric_difference_update(e)
    adj=defaultdict(list)
    for x,y in b:
        adj[x].append(y);adj[y].append(x)
    assert b and all(len(l)==2 for l in adj.values())
    todo=[next(iter(adj))]; seen=set(todo)
    while todo:
        for u in adj[todo.pop()]:
            if u not in seen: seen.add(u);todo.append(u)
    assert len(adj)==len(seen)==len(b)
    return len(b)

surv={5:[],6:[],7:[]}
boxes=lengths=0
for k in (5,6,7):
    for w in product((5,6,7),repeat=k):
        boxes+=1
        F=actual_wheel(w)
        has=False
        for mask in range(1<<k):
            S={i for i in range(k) if mask>>i&1}
            z=k+sum(w[i]-2 for i in S)-2*sum((i+1)%k in S for i in S)
            brute=boundary_length([F[0]]+[F[i+1] for i in S])
            assert z==brute
            lengths+=1
            has|=z in (8,16)
        for v in range(k):
            for size in range(1,k):
                S=[(v+j)%k for j in range(size)]
                z=2+sum(w[i]-2 for i in S)
                brute=boundary_length([F[i+1] for i in S])
                assert z==brute
                lengths+=1
                has|=z in (8,16)
        if not has:surv[k].append(''.join(map(str,w)))
assert surv=={5:['66666'],6:[],7:['6666666','7777777']}
assert boxes==3159 and lengths==sum(3**k*(2**k+k*(k-1)) for k in (5,6,7))
print("wheel words / literal boundary controls",boxes,lengths,surv)

def tri_torus(m,n):
    v=lambda i,j:(i%m,j%n)
    T=lambda *xs:tuple(sorted(xs))
    tri=set()
    for i in range(m):
        for j in range(n):
            a,b,c,d=v(i,j),v(i+1,j),v(i,j+1),v(i+1,j+1)
            if i%3==j%3==0:tri.update([T(a,b,c),T(b,c,d)])
            else:tri.update([T(a,b,d),T(a,c,d)])
    assert len(tri)==2*m*n
    E=defaultdict(list)
    for k,t in enumerate(sorted(tri)):
        for e in combinations(t,2):E[e].append(k)
    assert len(E)==3*m*n and all(len(x)==2 and x[0]!=x[1] for x in E.values())
    adj=defaultdict(set);G=[set() for _ in tri]
    for (a,b),(x,y) in E.items():
        adj[a].add(b);adj[b].add(a)
        assert y not in G[x]
        G[x].add(y);G[y].add(x)
    assert all(len(a)==3 for a in G)
    # Check links are the cyclic links of the displayed cubic dual faces.
    for v,D in adj.items():
        link={x:set() for x in D}
        for t in tri:
            if v in t:
                a,b=[x for x in t if x!=v]
                link[a].add(b);link[b].add(a)
        assert all(len(l)==2 for l in link.values())
        stack=[next(iter(D))]; seen=set(stack)
        while stack:
            for z in link[stack.pop()]:
                if z not in seen:seen.add(z);stack.append(z)
        assert seen==D
    hist=Counter(map(len,adj.values()));assert hist=={5:2*m*n//9,6:5*m*n//9,7:2*m*n//9}
    for (a,b) in E:
        assert not(len(adj[a])==len(adj[b])==5)
        for c in adj[a]&adj[b]:
            assert T(a,b,c) in tri
    assert sum({len(adj[a]),len(adj[b])}=={5,7} for a,b in E)==4*m*n//9
    return G,hist

def cycle(G,k):
    def go(path):
        if len(path)==k:return tuple(path) if path[0] in G[path[-1]] else None
        for u in sorted(G[path[-1]]):
            if u>path[0] and u not in path:
                z=go(path+[u])
                if z:return z
        return None
    for r in range(len(G)):
        z=go([r])
        if z:return z
    return None
for dims in ((6,6),(6,12),(9,9)):
    G,h=tri_torus(*dims)
    assert all(cycle(G,i) is None for i in (3,4,8))
    assert cycle(G,5) and cycle(G,16)
    assert 14*h[5]>=len(G) and 6*h[6]>=len(G)
    print("torus",dims,"graph order",len(G),"faces",dict(h),"C16",cycle(G,16))

