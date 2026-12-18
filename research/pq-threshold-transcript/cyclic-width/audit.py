from dataclasses import dataclass

def elim(p, rows, n, drop):
    a=[[x%p for x in row] for row in rows]; rank=0
    for j in range(n):
        piv=next((i for i in range(rank,len(a)) if a[i][j]),None)
        if piv is None: continue
        a[rank],a[piv]=a[piv],a[rank]; r=a[rank]
        z=pow(r[j],-1,p); a[rank]=r=[x*z%p for x in r]
        for i,t in enumerate(a):
            if i!=rank and t[j]:
                z=t[j];a[i]=[(x-z*y)%p for x,y in zip(t,r)]
        rank+=1
    if any(row[-1] and not any(row[:-1]) for row in a):return None
    front=tuple(tuple(row[drop:]) for row in a if any(row[drop:-1]) and not any(row[:drop]))
    eliminated=sum(any(row[:drop]) for row in a)
    return front,drop-eliminated

@dataclass
class Node:
    children:tuple
    frontier:tuple
    vertices:tuple=()
    eid:int=-1
    parent:int=-1
    value:object=None

class Audit:
    # Epoch labels nonnegative. Negative labels are shared global target coordinates.
    def __init__(self,p,d,r,bags,edges):
        self.p,self.d,self.r=p,d,r; self.g=tuple(range(-r,0))
        B=[set(b) for b in bags]; adj=[set() for _ in B]
        for i,j in edges:adj[i].add(j);adj[j].add(i)
        for i in range(len(B)):
            nbrs=list(adj[i])
            while len(nbrs)>3:
                j,k=nbrs.pop(),nbrs.pop(); u=len(B)
                B.append(B[i]);adj.append({i,j,k});adj[i]-={j,k};adj[i].add(u)
                for v in (j,k):adj[v].remove(i);adj[v].add(u)
                nbrs.append(u)
        orig=[set(b) for b in B]; self.nodes=[]; self.banks=[{} for _ in B]
        adj=[{j:orig[i]&orig[j] for j in js} for i,js in enumerate(adj)]
        def boundary(i):
            return tuple(sorted(set().union(*adj[i].values())))
        def node(n):
            self.nodes.append(n);return len(self.nodes)-1
        cur={i:node(Node((),boundary(i),tuple(sorted(b)),i)) for i,b in enumerate(B)}
        self.steps=0
        while len(cur)>1:
            matching=[];used=set()
            for i in cur:
                for j in sorted(adj[i]):
                    if i in used or j in used or len(adj[i])==len(adj[j])==3:continue
                    used|={i,j};matching.append((i,j))
            assert matching
            for i,j in matching:
                del adj[i][j];del adj[j][i]
                for k,sep in adj[j].items():
                    assert k not in adj[i]
                    del adj[k][j];adj[k][i]=sep;adj[i][k]=sep
                ca,cb=cur[i],cur.pop(j)
                cur[i]=node(Node((ca,cb),boundary(i)))
                self.nodes[ca].parent=self.nodes[cb].parent=cur[i]
        self.root=next(iter(cur.values()))
        for i in range(len(self.nodes)):self.update(i)

    def columns(self,vertices):
        return tuple((v,j) for v in vertices for j in range(self.d if v>=0 else 1))

    def update(self,i):
        self.steps+=1
        n=self.nodes[i]; keep=self.columns(self.g+n.frontier)
        if n.children:
            inputs=[]; exponent=0
            for c in n.children:
                child=self.nodes[c]
                if child.value is None:n.value=None;return
                rows,z=child.value;exponent+=z
                cols=self.columns(self.g+child.frontier)
                inputs.extend((dict(zip(cols,row[:-1])),row[-1]) for row in rows)
            scope=self.columns(self.g+tuple(sorted(set().union(*(self.nodes[c].frontier for c in n.children)))))
        else:
            inputs=list(self.banks[n.eid].values()); exponent=0
            scope=self.columns(self.g+n.vertices)
        ks=set(keep)
        gone=tuple(v for v in scope if v not in ks)
        columns=gone+keep
        a=elim(self.p,([c.get(v,0) for v in columns]+[rhs] for c,rhs in inputs),len(columns),len(gone))
        n.value=(a[0],a[1]+exponent) if a is not None else None

    def set_bank(self,i,key,record):
        if record is None:del self.banks[i][key]
        else:self.banks[i][key]=record
        while i>=0:
            self.update(i); i=self.nodes[i].parent

    def dimensions(self):
        a=self.nodes[self.root].value
        return (self.r-len(a[0]),a[1]) if a is not None else None

    def allows(self,s):
        a=self.nodes[self.root].value
        return a is not None and all((sum(x*y for x,y in zip(s,row))-row[-1])%self.p==0 for row in a[0])
