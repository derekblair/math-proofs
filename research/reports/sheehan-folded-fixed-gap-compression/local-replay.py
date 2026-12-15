"""Literal edge-subset test of weighted gap signatures."""
from collections import Counter

# External labels: 0=left A, 1=left B, 2=right A, 3=right B.
def key(*paths):
    return tuple(sorted(tuple(sorted(p)) for p in paths))

def expected(g):
    d=Counter()
    d[(key((0,2),(1,3)),0)]=1
    d[(key((0,1)),1)]=d[(key((2,3)),1)]=1
    d[(key((0,2 if g%2==0 else 3)),g)]=1
    d[(key((1,3 if g%2==0 else 2)),g)]=1
    if g>=2:d[(key((0,1),(2,3)),2)]=g-1
    return d

def literal(g):
    A=lambda i:4+2*i
    B=lambda i:5+2*i
    edges=[(0,A(0),0),(1,B(0),0)]
    for i in range(g):
        edges.append((A(i),B(i),1))
        if i+1<g:
            edges.extend(((A(i),A(i+1),0),(B(i),B(i+1),0)))
    edges.extend(((A(g-1),2,0),(B(g-1),3,0)))
    deg=[0]*(2*g+4)
    adj=[[] for _ in deg]
    rem=Counter(v for a,b,_ in edges for v in (a,b))
    out=Counter()
    def rec(i,rungs):
        if i==len(edges):
            used=set()
            pairs=[]
            for s in range(4):
                if deg[s]==0 or s in used:continue
                z=s;prev=-1;used.add(z)
                while True:
                    nxt=[w for w in adj[z] if w!=prev]
                    if not nxt:break
                    prev,z=z,nxt[0]
                    if z in used:return
                    used.add(z)
                assert z<4 and z!=s
                pairs.append((s,z))
            if len(used-{0,1,2,3})==2*g:
                out[(key(*pairs),rungs)]+=1
            return
        a,b,w=edges[i]
        rem[a]-=1;rem[b]-=1
        if (a<4 or deg[a]+rem[a]>=2) and (b<4 or deg[b]+rem[b]>=2):
            rec(i+1,rungs)
        if deg[a]<(1 if a<4 else 2) and deg[b]<(1 if b<4 else 2):
            deg[a]+=1;deg[b]+=1;adj[a].append(b);adj[b].append(a)
            rec(i+1,rungs+w)
            deg[a]-=1;deg[b]-=1;adj[a].pop();adj[b].pop()
        rem[a]+=1;rem[b]+=1
    rec(0,0)
    return out

if __name__=='__main__':
    for g in range(1,15):
        assert literal(g)==expected(g),(g,literal(g),expected(g))
    print('Exact local weighted signatures on 14 literal fixed gaps')
