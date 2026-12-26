from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

assert Q(4746,3373) < Q(1408,1000)
assert 1+Q(297,1000)*Q(1373,1000)==Q(1407781,1000000)<Q(1408,1000)
assert Q(703,1000)*Q(2002,1000)==Q(1407406,1000000)<Q(1408,1000)
P=list(combinations(range(5),2))
r=Random(2602026)
def run(n, edges):
    edge=set(edges)
    def e(u,v): return tuple(sorted((u,v)))
    N={uv:set() for uv in edge}
    ts=0
    for a,b,c in combinations(range(n),3):
        if {(a,b),(a,c),(b,c)}<=edge:
            ts+=1
            for uv,w in [((a,b),c),((a,c),b),((b,c),a)]:N[uv].add(w)
    assert sum(map(len,N.values()))==3*ts
    for u,v in edge:
        assert N[u,v]=={z for z in range(n) if e(u,z) in edge and e(v,z) in edge}
    W={(p,u,v):r.randint(-3,3) for p in P for uv in sorted(edge) for u,v in (uv,uv[::-1])}
    U=[[r.randint(-3,3) for v in range(n)] for i in range(5)]
    tests=0
    owners=set()
    for order in (P,P[::-1]):
      for d in sorted({0,1,2,3,n}):
        rank={p:j for j,p in enumerate(order)}
        heavy={uv for uv in edge if len(N[uv])>d}
        assert d*len(heavy)<=3*ts
        expected=[0]*11
        num=[0]*11
        for x in permutations(range(n),5):
          if not all(e(x[i],x[j]) in edge for i,j in P):continue
          b=next((k for k,(i,j) in enumerate(order) if e(x[i],x[j]) not in heavy),10)
          num[b]+=1
          a=1
          for i,j in P:a*=W[((i,j),x[i],x[j])]
          for i in range(5):a*=U[i][x[i]]
          expected[b]+=a
        owners|={i for i,x in enumerate(num) if x}
        actual=[0]*11
        for k,root in enumerate(order):
          q,s=root
          roles=[i for i in range(5) if i not in root]
          for uv in sorted(edge-heavy):
            for u,v in (uv,uv[::-1]):
              fixed={q:u,s:v}
              def f(i,j,x,y):
                if i>j:i,j,x,y=j,i,y,x
                if rank[i,j]<k and e(x,y) not in heavy:return 0
                return W.get(((i,j),x,y),0)
              D=sorted(N[uv])
              t=len(D)
              us={i:[U[i][x]*f(q,i,u,x)*f(s,i,v,x) for x in D] for i in roles}
              mats=[[[us[i][a]*f(i,j,x,y) for y in D] for a,x in enumerate(D)]
                    for i,j in zip(roles,roles[1:]+roles[:1])]
              A,B,C=mats
              trace=0
              for i,j in product(range(t),repeat=2):
                trace+=sum(A[i][h]*B[h][j] for h in range(t))*C[j][i]
              actual[k]+=trace*U[q][u]*U[s][v]*W[root,u,v]
        for x in product(range(n),repeat=5):
          if not all(e(x[i],x[j]) in heavy for i,j in P):continue
          a=1
          for i,j in P:a*=W[((i,j),x[i],x[j])]
          for i in range(5):a*=U[i][x[i]]
          actual[10]+=a
        assert actual==expected,(n,d,actual,expected)
        tests+=1
    return tests,owners
fixtures=[(6,list(combinations(range(6),2)))]
for i in range(30):
    n=r.randrange(5,9)
    universe=list(combinations(range(n),2))
    edges={x for x in universe if r.randrange(6)<i%6}
    if i%2:
        edges.update(combinations(r.sample(range(n),5),2))
        edges={tuple(sorted(x)) for x in edges}
    fixtures.append((n,sorted(edges)))
cnt=0
owners=set()
for n,es in fixtures:
    c,o=run(n,es)
    cnt+=c
    owners|=o
assert 10 in owners and len(owners)>=5
print(f'{len(fixtures)} fixtures; {cnt} exact disjoint signed branch comparisons; owner slots {sorted(owners)}')
