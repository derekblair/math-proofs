"""Check implicit Hall separation against exact explicit atom max-flow."""
from fractions import Fraction as F
from itertools import product
from collections import deque
from math import prod
from random import Random

def maxflow(p,lam):
    G={};adj={}
    def edge(a,b,c):
        G[a,b]=F(c);G[b,a]=F(0)
        adj.setdefault(a,[]).append(b);adj.setdefault(b,[]).append(a)
    D=[range(len(x))for x in p]
    for z in product(*D):
        atom=('a',z);edge('s',atom,prod(p[i][x]for i,x in enumerate(z)))
        for i,j in enumerate(z):edge(atom,('c',i,j),1)
    for i,d in enumerate(D):
        for j in d:edge(('c',i,j),'t',lam[i]/len(d))
    val=F(0)
    while True:
        Q=deque(['s']);prev={'s':None}
        while Q and 't' not in prev:
            a=Q.popleft()
            for b in adj.get(a,()):
                if G[a,b]>0 and b not in prev:prev[b]=a;Q.append(b)
        if 't' not in prev:return val
        s='t';edges=[]
        while s!='s':
            u=prev[s];edges.append((u,s));s=u
        d=min(G[e]for e in edges)
        val+=d
        for u,v in edges:G[u,v]-=d;G[v,u]+=d

def max_violation(p,lam):
    sums=[]
    for D in p:
        A=[F(0)]
        for x in sorted(D):A.append(A[-1]+x)
        sums.append(A)
    best=F(0)
    for z in product(*(range(len(A))for A in sums)):
        gap=sum(lam[i]*j/len(p[i])for i,j in enumerate(z))-1+prod(
            1-sums[i][j]for i,j in enumerate(z))
        best=max(best,gap)
    return best

def main():
    rand=Random(25129);tests=bad=zero=0
    for _ in range(225):
        n=rand.randrange(1,5);p=[]
        for i in range(n):
            a=[rand.randrange(9)for _ in range(rand.randrange(2,5))]
            if not sum(a):a[0]=1
            p.append([F(x,sum(a))for x in a])
        m=[rand.randrange(10)for _ in p]
        if not sum(m):m[0]=1
        U=[F(x,sum(m))for x in m]
        gap=max_violation(p,U)
        assert maxflow(p,U)==1-gap
        tests+=1;bad+=gap>0;zero+=any(x==0 for d in p for x in d)
    a=[F(49,100),F(49,100),F(2,100)]
    assert max(a)**2<F(1,3) and 1-(1-a[-1])**2==F(99,2500)<F(1,3)
    print(tests,"exact flow-versus-Hall comparisons;",bad,"negative cases;",zero,
          "zero-spectral cases; ternary separator")
if __name__=="__main__":main()
