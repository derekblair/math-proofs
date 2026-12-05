"""All internal old vertices lie on all three exact shortest supports."""
from itertools import product
from heapq import heappop,heappush
from exact_check import model

def realize(N):
    P=model(N); U=max(map(max,P)); B=1000*U
    g01,g02,g12=range(3*N+6,3*N+9); GS=(g01,g02,g12)
    src=lambda h:3*N+9+h
    dst=lambda h:3*N+12+h
    F=lambda i:[h for h in range(3) if h!=i]
    a=lambda i,h:3*N+2*i+F(i).index(h)
    Q=[tuple(B+r%N+x for x in z) for r,z in enumerate(P)]
    for i in range(3):
        h1,h2=F(i)
        Q.append(tuple(B+N-4*U*(h==h1) for h in range(3)))
        Q.append(tuple(B+N+1-5*U*(h==h1)-8*U*(h==h2) for h in range(3)))
    Q.extend(tuple(B+U*x for x in row) for row in ((100,-100,0),(300,0,-400),(0,100,-100)))
    T=max(map(max,Q))+20*U
    A=[[] for _ in range(3*N+15)]; labels={}
    def add(u,v,w,h):
        assert w>0 and (u,v) not in labels
        if u<=g12 and v<=g12:
            assert all(Q[v][i]-Q[u][i]<=w for i in range(3))
            assert [i for i in range(3) if Q[v][i]-Q[u][i]==w]==[h]
        A[u].append((v,w)); labels[u,v]=h
    def arc(u,v,h):add(u,v,Q[v][h]-Q[u][h],h)
    def start(u,h):add(src(h),u,Q[u][h],h)
    def end(u,h):add(u,dst(h),T-Q[u][h],h)
    arc(g01,g02,0);end(g02,0)
    start(g01,1);end(g12,1)
    start(g02,2);arc(g02,g12,2)
    for i in range(3):
        h1,h2=F(i)
        start(i*N,i)
        for r in range(N-1):arc(i*N+r,i*N+r+1,i)
        arc((i+1)*N-1,a(i,h1),i);arc(a(i,h1),a(i,h2),i);end(a(i,h2),i)
        for h in F(i):
            if h==0:start(a(i,h),0)
            if h==1:arc(g01,a(i,h),1)
            if h==2:arc(g12,a(i,h),2)
            for r in range(i*N,(i+1)*N):
                arc(a(i,h),r,h)
                if h==0:arc(r,g01,0)
                if h==1:arc(r,g12,1)
                if h==2:end(r,2)
    return P,Q,A,T,src,dst,a,GS,labels

def dijkstra(G,s):
    D={s:0};H=[(0,s)]
    while H:
        a,u=heappop(H)
        if a!=D[u]:continue
        for v,w in G[u]:
            x=a+w
            if x<D.get(v,x+1):D[v]=x;heappush(H,(x,v))
    return D

def verify(N):
    P,Q,G,T,src,dst,a,gs,labels=realize(N); rev=[[] for _ in G]
    for u,R in enumerate(G):
        for v,w in R:rev[v].append((u,w))
    support=[set() for _ in G];union=set();Paths=[];lhs=[]
    g01,g02,g12=gs; gates=({g01,g02},{g01,g12},{g02,g12})
    for h in range(3):
        F=dijkstra(G,src(h));R=dijkstra(rev,dst(h));lhs.append(F)
        assert F[dst(h)]==T
        assert all(F[i]==Q[i][h] for i in range(3*N))
        E={(u,v) for u,adj in enumerate(G) for v,w in adj if u in F and v in R and F[u]+w+R[v]==T}
        assert {e for e in labels if labels[e]==h}==E
        union|=E
        for u,v in E:support[u].add(h);support[v].add(h)
        def paths(P):
            v=P[-1]
            if v==dst(h):yield P;return
            for u,w in G[v]:
                if (v,u) in E:yield from paths(P+(u,))
        W=list(paths((src(h),)))
        old=set(range(h*N,(h+1)*N))
        H=[a(h,j) for j in range(3) if j!=h]
        base=tuple([src(h),*sorted(old),*H,dst(h)])
        assert len(W)==1+2*N and base in W
        for P1 in W:
            if P1==base:continue
            assert gates[h]<=set(P1) and set(P1).isdisjoint(old|set(H))
            assert sum(a(i,h) in P1 for i in range(3) if i!=h)==1
        Paths.append(W)
    assert union==set(labels)
    assert all(support[v]=={0,1,2} for v in range(3*N))
    assert all(support[a(i,h)]=={i,h} for i in range(3) for h in range(3) if i!=h)
    assert [support[u] for u in gs]==[{0,1},{0,2},{1,2}]
    assert all(support[src(h)]==support[dst(h)]=={h} for h in range(3))
    trimmed=[[(v,w) for v,w in E if (i,v) in union] for i,E in enumerate(G)]
    assert all(dijkstra(trimmed,src(h))==lhs[h] for h in range(3))
    disjoint=0
    for pp in product(*Paths):
        if sum(map(len,pp))==len({v for p in pp for v in p}):disjoint+=1
    assert disjoint==1
    print(N,'vertices',len(G),'arcs',len(union),'all-3 vertices',3*N,
          'routes per label',2*N+1,'tuples',(2*N+1)**3,'disjoint',disjoint)
if __name__=='__main__':
    for n in (3,5,7,9,12,20,35):verify(n)
