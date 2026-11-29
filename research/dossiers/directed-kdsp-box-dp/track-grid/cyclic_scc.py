from construct import core,protect
from fractions import Fraction
from heapq import heappop, heappush
import sys

def interp(P,pins):
    w={}
    for p in P:
        A=[(i,pins[u]) for i,u in enumerate(p[1:-1],1) if u in pins]
        assert A
        b=0
        for i,u in enumerate(p[1:-1],1):
            while b+1<len(A) and i>A[b+1][0]: b+=1
            x,v=A[b]
            if i<=x or b+1==len(A):w[u]=v
            else:
                y,z=A[b+1]
                w[u]=v+Fraction((i-x)*(z-v),y-x)
    return w

def gen(s):
    V,E,P,ports=core(s)
    n=s*s
    d=[{**{u:q for q,u in enumerate(p)}, **dict(z)} for p,z in zip(P,ports)]
    def cross(e,t,q):
        i,j=e,(e+1)%4
        a,b=t,t+q
        if i%2:a,b=b,a
        u,v=2*(e*n+a)+1,2*(e*n+b)
        return [(u,v,d[i][v]-d[i][u],i),(v,u,d[j][u]-d[j][v],j)]
    A=sum((cross(e,t,1) for e in (0,2) for t in range(2*s,n-2*s)),[])
    q=s+2
    B=sum((cross(e,t,q) for e in (1,3) for t in range(3*s,n-3*s-q+1)),[])
    return V,E,A,B,P,ports,d

def potentials(s,P,ds,A):
    result=[]
    n=s*s
    for i,d in enumerate(ds):
        pins=d.copy()
        for e in (0,2):
            if i in (e,(e+1)%4):continue
            Q={(u,v) for u,v,w,j in A if j==e}
            # The bridge t connects u on owner e+1 to v on owner e.
            j=(e+1)%4
            k=e if (i-e)%4==3 else j
            p=P[k][1:-1]
            I={u:pos for pos,u in enumerate(p)}
            for u,v in Q:
                a,b=(v,u) if k==e else (u,v)
                pos=I[a]
                value=Fraction(pins[p[pos-1]]+pins[p[pos+1]],2)
                pins[a]=pins[b]=value
        full=interp(P,pins)
        full.update({u:x for u,x in d.items() if u>=8*n})
        result.append(full)
    return result

def check(s, protected):
    assert s>=12
    n=s*s
    q=s+2
    V,E,A,B,P,ports,d=gen(s)
    cross_edges=set(A+B)
    F=potentials(s,P,d,A)
    for i,f in enumerate(F):
        for u,v,w,j in E+A+B:
            if u in f and v in f:
                delta=f[v]-f[u]
                assert delta<=w and (i!=j or delta==w)
                if i!=j and (u,v,w,j) in cross_edges:
                    assert delta<w
    K=E+A+B
    if protected:
        V,K,P=protect(s,V,K,P,ports)
    G=[[] for _ in range(V)]
    R=[[] for _ in G]
    for u,v,w,j in K:
        assert w>=1
        G[u].append((v,w))
        R[v].append((u,w))
    def dijkstra(adj,source):
        dist={source:0}
        pq=[(0,source)]
        while pq:
            val,u=heappop(pq)
            if val!=dist[u]:
                continue
            for v,w in adj[u]:
                if val+w<dist.get(v,1<<100):
                    dist[v]=val+w
                    heappush(pq,(dist[v],v))
        return dist
    def reach(adj,source):
        queue=[source]
        seen={source}
        for u in queue:
            for v,_ in adj[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        return seen
    sets=[]
    mandatory=[]
    for i,p in enumerate(P):
        f=dijkstra(G,p[0])
        r=dijkstra(R,p[-1])
        length=f[p[-1]]
        expected = (2*n+1)*(2*n+4 if protected else 1) if i<4 else (2*n+1 if i%2==0 else 2)
        assert length==expected
        opt={}
        for u,v,w,j in K:
            ok=f.get(u,1<<100)+w+r.get(v,1<<100)==length
            assert ok==(j==i),(s,protected,i,u,v,w,j,ok)
            if ok:
                opt.setdefault(u,[]).append(v)
                opt.setdefault(v,[])
        topo=sorted(opt,key=f.__getitem__)
        fwd=dict.fromkeys(opt,0)
        bwd=dict.fromkeys(opt,0)
        fwd[p[0]]=1
        bwd[p[-1]]=1
        for u in topo:
            for v in opt[u]:
                fwd[v]+=fwd[u]
        for u in reversed(topo):
            for v in opt[u]:
                bwd[u]+=bwd[v]
        assert (fwd[p[-1]]==2) if i>=4 else (fwd[p[-1]]>=2*n+1)
        forced={u for u in opt if fwd[u]*bwd[u]==fwd[p[-1]]}
        sets.append(set(opt))
        mandatory.append(forced)
    for i in range(len(P)):
        for j in range(i+1,len(P)):
            common=sets[i]&sets[j]
            want=(j<4 and (j-i)%4 in (1,3)) or (i<4 and j==4+2*i) or (i>=4 and i%2==0 and j==i+1)
            assert bool(common)==want and not (common&(mandatory[i]|mandatory[j]))
    names={}
    def site(e,t,b):
        return 2*(e*n+t)+b
    rows=s-10
    first=3*s+1
    last=first+rows*q-1
    assert last<=n-3*s-q+1
    anchor=site(0,first,1)
    C=reach(G,anchor)&reach(R,anchor)
    undirect={tuple(sorted((u,v))) for u,v,w,j in K}
    intervals=range(first,last+1)
    for t in intervals:
        chain=(site(1,t,0),site(0,t,1),site(0,t+1,0),site(3,t+s+1,1),site(3,t-1,0),site(2,t-1,1),site(2,t,0),site(1,t,1))
        assert len(set(chain))==8
        assert set(chain)<=C and not (set(chain)&names.keys())
        assert all(tuple(sorted((u,v))) in undirect for u,v in zip(chain,chain[1:]))
        for u in chain:
            names[u]=t-first
    minor={tuple(sorted((names[u],names[v]))) for u,v in undirect if u in names and v in names}
    for p in range(rows*q):
        if p%q!=q-1:
            assert (p,p+1) in minor
        if p+q<rows*q:
            assert (p,p+q) in minor
    print(f's={s} protected={protected} vertices={V} arcs={len(K)} SCC={len(C)} physical_grid={rows}x{q}')

if __name__=='__main__':
    for s in map(int,sys.argv[1:] or ['12','16','30','50']):
        check(s,False)
        check(s,True)
