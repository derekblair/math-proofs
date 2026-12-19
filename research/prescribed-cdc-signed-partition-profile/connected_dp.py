"""Exact connected one-bit detachment DP, with optional partition dominance."""
from functools import lru_cache
from itertools import product
from random import Random

class Algo:
    def __init__(self,k,prune):
        self.n=k
        self.prune=prune
        self.bot=tuple(range(k))
        self.top=(0,)*k

    @lru_cache(None)
    def join(self,a,b):
        r=list(a)
        for i in range(self.n):
            x,y=r[i],r[b[i]]
            if x!=y:
                z=min(x,y)
                s=max(x,y)
                r=[z if j==s else j for j in r]
        return tuple(r)

    @lru_cache(None)
    def merge(self,p,u,v):
        x,y=sorted((p[u],p[v]))
        if x==y:return p
        return tuple(x if j==y else j for j in p)

    @lru_cache(None)
    def coarser(self,a,b):
        return all(a[i]==a[b[i]] for i in range(self.n))

    def keep(self,states,key,c):
        t=states.setdefault(key,set())
        if self.prune:
            if any(self.coarser(a,c) for a in t):return
            small=[a for a in t if self.coarser(c,a)]
            t.difference_update(small)
        t.add(c)

    @lru_cache(None)
    def solve(self,t):
        if isinstance(t,int):
            return ({(0,-1):{self.bot}}, {(1<<t,t):{self.bot}})
        a,b=(self.solve(q)for q in t)
        zero,one={},{}
        for s,u in ((0,1),(1,0)):
            for (p,i),xs in a[s].items():
                for (q,j),ys in b[u].items():
                    z=p^q;iopen=max(i,j)
                    for x,y in product(xs,ys):
                        self.keep(one,(z,iopen),self.join(x,y))
        for (p,i),xs in a[1].items():
            for (q,j),ys in b[1].items():
                for x,y in product(xs,ys):
                    self.keep(zero,(p^q,-1),self.merge(self.join(x,y),i,j))
        return zero,one

    def closed(self,x,y):
        a,b=self.solve(x),self.solve(y)
        out={}
        for s in (0,1):
            for (p,i),xs in a[s].items():
                for (q,j),ys in b[s].items():
                    for c,d in product(xs,ys):
                        z=self.join(c,d)
                        if s:z=self.merge(z,i,j)
                        self.keep(out,p^q,z)
        return out

def literal(x,y,k):
    adj=[];marks={}
    def new():
        adj.append(set());return len(adj)-1
    def edge(i,j):adj[i].add(j);adj[j].add(i)
    def add(t):
        i=new()
        if isinstance(t,int):marks[i]=t
        else:edge(i,add(t[0]));edge(i,add(t[1]))
        return i
    r=add(x);s=add(y);edge(r,s)
    E=[(i,j)for i,t in enumerate(adj)for j in sorted(t)if i<j]
    out={}
    I=set(range(len(adj)))-set(marks)
    A=Algo(k,False)
    for m in range(1<<len(E)):
        D=[set()for _ in adj]
        for e,(i,j) in enumerate(E):
            if m>>e&1:D[i].add(j);D[j].add(i)
        if any(len(D[i])!=2 for i in I):continue
        part=A.bot;par=0
        seen=set()
        for i,v in marks.items():
            if not D[i]:continue
            par^=1<<v
            if i in seen:continue
            j=i;p=-1
            while True:
                seen.add(j)
                nex=D[j]-{p}
                if not nex:break
                p,j=j,next(iter(nex))
            part=A.merge(part,v,marks[j])
        out.setdefault(par,set()).add(part)
    return out

def random(n,k,r):
    if n==1:return r.randrange(k)
    p=r.randrange(1,n)
    return random(p,k,r),random(n-p,k,r)

if __name__=='__main__':
    R=Random(4135);tc=0;found=0
    for k in range(1,7):
        A=Algo(k,False);B=Algo(k,True)
        for n in range(2,9):
            for _ in range(9):
                a=R.randrange(1,n)
                x,y=random(a,k,R),random(n-a,k,R)
                f=literal(x,y,k)
                assert f==A.closed(x,y)
                g=B.closed(x,y)
                assert {p:{u for u in v if not any(w!=u and B.coarser(w,u) for w in v)}
                        for p,v in f.items()}==g
                tc+=1;found+=B.top in g.get(0,set())
    print('PASS literal selected edge sets and dominance:',tc,'trees, connected zero states:',found)
