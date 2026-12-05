"""Exact synthetic-only dynamic normalized Shamir-refresh metadata audit."""
def project(rows, n, forget, p):
    """Affine rows with forgotten coordinates first; return projected rows."""
    a=[[x%p for x in r] for r in rows]
    t=0
    for j in range(n):
        i=next((i for i in range(t,len(a)) if a[i][j]),None)
        if i is None:continue
        a[t],a[i]=a[i],a[t]
        q=pow(a[t][j],-1,p)
        a[t]=[x*q%p for x in a[t]]
        for i in range(t+1,len(a)):
            q=a[i][j]
            if q:a[i]=[(x-q*y)%p for x,y in zip(a[i],a[t])]
        t+=1
    if any(r[-1] for r in a[t:]):return None
    return [r[forget:] for r in a[:t] if not any(r[:forget])]

class Cluster:
    def __init__(self, ports, payload=None, children=None, level=0):
        self.ports=tuple(sorted(ports))
        assert len(self.ports)<=3
        self.payload=payload
        self.children=children
        self.level=level
        self.parent=None
        self.rows=None

class Audit:
    """Bank IDs 0..T-1 are direct; T+i is the i-th listed edge.
    Sites are public zero-based indices; only small prime fields in this replay.
    """
    def __init__(self, T, edges, d, p, points):
        assert T>=1 and d>=1 and len(set(points))==len(points) and all(0<x<p for x in points)
        self.d=d; self.p=p; self.T=T
        self.basis=[]
        for x in points:
            v=1;r=[]
            for _ in range(d):v=v*x%p;r.append(v)
            self.basis.append(r)
        self.banks=[{} for _ in range(T+len(edges))]
        self.site_order=[[] for _ in self.banks]
        self.leaves=[None]*len(self.banks)
        adj=[[]for _ in range(T)]
        for i,(u,v) in enumerate(edges):
            assert 0<=u<v<T
            adj[u].append(T+i);adj[v].append(T+i)
        # Original forest: expand each epoch into a chain with one port-position
        # node per incident difference bank, plus one attached direct bank.
        g=[]; payload=[]; edge_ends=[]
        def vertex(k):
            i=len(g);g.append({});payload.append(k);return i
        def link(i,j):
            e=len(edge_ends);edge_ends.append((i,j));g[i][j]=g[j][i]=e
        sites=[[]for _ in edges]
        for i, links in enumerate(adj):
            prev=None
            for b in [i]+links:
                v=vertex(None)
                if prev is not None:link(prev,v)
                prev=v
                if b==i:link(v,vertex(i))
                else:sites[b-T].append(v)
        for b,(u,v) in enumerate(sites,T):
            w=vertex(b);link(u,w);link(v,w)
        self.N=len(g)
        assert len(edge_ends)==self.N-T+len(edges) # components T-|edges|
        cl={i:Cluster(nbr.values(),payload[i]) for i,nbr in enumerate(g)}
        graph={i:nbr for i,nbr in enumerate(g) if nbr}
        self.roots=[]; self.height=0;self.last_work=0
        for i,c in cl.items():
            if c.payload is not None:self.leaves[c.payload]=c
            self.recompute(c)
            if not c.ports:self.roots.append(c)
        assert all(self.leaves)
        while graph:
            self.height+=1; matched={}; pairs=[]
            for i,nb in graph.items():
                if i in matched:continue
                for j in nb:
                    if j in matched or len(nb)==len(graph[j])==3:continue
                    matched[i]=matched[j]=i;pairs.append((i,j));break
            assert pairs,"input forest required"
            for i,j in pairs:
                a,b=cl[i],cl[j]
                x=Cluster(set(a.ports)^set(b.ports), None,(a,b),self.height)
                a.parent=b.parent=x;cl[i]=x
                self.recompute(x)
            nxt={i:{} for i in graph if matched.get(i,i)==i}
            for i,nb in graph.items():
                u=matched.get(i,i)
                for j,e in nb.items():
                    v=matched.get(j,j)
                    if u!=v:
                        assert v not in nxt[u],"input forest required"
                        nxt[u][v]=e
            for i,nb in nxt.items():
                if not nb:self.roots.append(cl[i])
            graph={i:nb for i,nb in nxt.items() if nb}
        self.bad=sum(c.rows is None for c in self.roots)

    def recompute(self,c):
        d=self.d;p=self.p;l=len(c.ports)
        if c.children is None:
            i=c.payload
            if i is None:
                a=[]
                for x in range(1,l):
                    for j in range(d):
                        r=[0]*(l*d+1);r[j]=1;r[x*d+j]=-1;a.append(r)
            elif i<self.T:
                assert l==1
                a=[self.basis[j]+[-1] for j in self.site_order[i][:d+1]]
            else:
                assert l==2
                a=[[-x for x in self.basis[j]]+self.basis[j]+[0] for j in self.site_order[i][:d]]
            c.rows=project(a,l*d,0,p);return
        a,b=c.children
        if a.rows is None or b.rows is None:c.rows=None;return
        common=set(a.ports)&set(b.ports)
        assert len(common)==1
        E=tuple(common)+c.ports
        def embed(t,S):
            i={e:j for j,e in enumerate(t.ports)}
            return [[v for e in E for v in (r[i[e]*d:(i[e]+1)*d]if e in i else [0]*d)]+[r[-1]] for r in S]
        c.rows=project(embed(a,a.rows)+embed(b,b.rows),len(E)*d,d,p)

    def update_many(self, operations):
        """Each operation (bank,site,+1 or -1); deletions require an extant count."""
        touched=set()
        for b,x,q in operations:
            assert 0<=b<len(self.banks) and 0<=x<len(self.basis) and q in (-1,1)
            D=self.banks[b];L=self.site_order[b]
            before,j=D.get(x,(0,len(L)));after=before+q
            assert after>=0
            if not before:
                D[x]=(after,j);L.append(x)
            elif not after:
                tail=L.pop();del D[x]
                if tail!=x:
                    L[j]=tail;D[tail]=(D[tail][0],j)
            else:D[x]=(after,j)
            if bool(before)!=bool(after):touched.add(self.leaves[b])
        self.last_work=0
        if not touched:return self.bad==0
        buckets=[set() for _ in range(self.height+1)]
        buckets[0]=touched
        for bucket in buckets:
            for c in bucket:
                self.last_work+=1
                was=c.rows is None
                self.recompute(c)
                if c.parent is None:self.bad+=int(c.rows is None)-int(was)
                else:buckets[c.parent.level].add(c.parent)
        return self.bad==0
