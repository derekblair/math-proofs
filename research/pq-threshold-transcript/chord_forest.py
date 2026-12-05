#!/usr/bin/env python3
"""Joint synthetic metadata contingencies, including sparse off-forest pairs."""
from collections import defaultdict,deque
from batch_forest import Audit
from verify import linear,canonical


class ChordAudit(Audit):
    def query_chords(self,marks):
        if not self.private:return False
        d=self.d;p=self.p;Z=[0]*d
        touches=defaultdict(set)
        direct=defaultdict(set)
        listed=defaultdict(set)
        extra=defaultdict(set)
        keep=set()
        for u,v,j in marks:
            assert 0<=u<self.n and 0<=j<len(self.eval)
            touches[self.comp[u]].add(u)
            if v is None:
                direct[u].add(j);continue
            assert 0<=v<self.n and v!=u
            touches[self.comp[v]].add(v)
            if frozenset((u,v)) in self.E:
                if self.par[u]==v:u,v=v,u
                listed[u,v].add(j)
            else:
                keep.update((u,v))
                extra[tuple(sorted((u,v)))].add(j)
        R={};H={};adj={}
        for vertices in touches.values():
            P=sorted(vertices,key=self.tin.__getitem__)
            vertices.update(self.lca(u,v) for u,v in zip(P,P[1:]))
            S=[]
            for v in sorted(vertices,key=self.tin.__getitem__):
                H[v]=self.marginal[v]+[self.eval[j]+[-1] for j in list(direct[v])[:d+1]]
                adj[v]=set()
                while S and not self.above(S[-1],v):S.pop()
                if S:
                    u=S[-1]
                    adj[u].add(v);adj[v].add(u)
                    R[u,v]=self.path(u,v)+self.diff_rows(listed[u,v])
                S.append(v)
        def orient(u,v):
            if (u,v) in R:return R[u,v]
            return [a[d:2*d]+a[:d]+a[-1:] for a in R[v,u]]
        def remove(u,v):
            adj[u].remove(v);adj[v].remove(u)
            if (u,v) in R:del R[u,v]
            else:del R[v,u]

        Q=deque(u for u,A in adj.items() if u not in keep and len(A)<=2)
        while Q:
            u=Q.popleft()
            if u not in adj or len(adj[u])>2:continue
            a=list(adj[u])
            if len(a)==0:
                if linear(H[u],d,p) is None:return False
            elif len(a)==1:
                v=a[0]
                req=[Z+r for r in H[u]]
                carry=self.proj(orient(v,u)+req,2*d,list(range(d)))
                if carry is None:return False
                vspace=linear(H[v]+carry,d,p)
                if vspace is None:return False
                H[v]=canonical(vspace,d,p)
                remove(u,v);Q.append(v) if v not in keep else None
            else:
                v,w=a
                req=[Z+r[:-1]+Z+r[-1:] for r in H[u]]
                P=[r[:-1]+Z+r[-1:] for r in orient(v,u)]
                B=[Z+r for r in orient(u,w)]
                carry=self.proj(P+req+B,3*d,list(range(d))+list(range(2*d,3*d)))
                if carry is None:return False
                remove(u,v);remove(u,w)
                assert w not in adj[v]
                adj[v].add(w);adj[w].add(v)
                R[v,w]=carry
                # Degree-two elimination does not change either neighboring degree.
            del H[u];del adj[u]
        self.last_core=len(H)
        assert len(H)<=2*len(keep) and all(u in keep or len(A)>=3 for u,A in adj.items())
        if not H:return True
        pos={u:i for i,u in enumerate(H)};n=d*len(pos)
        matrix=[]
        def append(rows,positions):
            for r in rows:
                L=[0]*(n+1)
                L[-1]=r[-1]
                for i,v in enumerate(positions):
                    at=d*pos[v]
                    L[at:at+d]=r[d*i:d*(i+1)]
                matrix.append(L)
        for u,A in H.items():append(A,[u])
        for (u,v),P in R.items():append(P,[u,v])
        for (u,v),sites in extra.items():append(self.diff_rows(sites),[u,v])
        return linear(matrix,n,p) is not None

    def diff_rows(self,sites):
        return [[-x for x in self.eval[j]]+self.eval[j]+[0] for j in list(sites)[:self.d]]
