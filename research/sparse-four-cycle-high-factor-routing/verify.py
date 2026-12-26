from incumbent import literal,solver
from itertools import combinations
from collections import defaultdict
from random import Random
from fractions import Fraction as Q

def routed(n,ed,d,t,rng):
    N=[set() for _ in range(n)]
    for u,v in ed: N[u].add(v); N[v].add(u)
    def w(u,v): return ed[(min(u,v),max(u,v))]
    H={u for u in range(n) if len(N[u])>d}
    M={u for u in range(n) if t<len(N[u])<=d}
    L=set(range(n))-H-M
    groups={u:rng.randrange(1,4) for u in H}
    S=defaultdict(dict)
    for y in M|L:
        for x in N[y]&M:
            for z in N[y]&H:
                S[z][x]=S[z].get(x,0)+w(x,y)*w(y,z)*(Q(1,2) if y in M else 1)
    A={u:{x:w(x,u) for x in N[u]&M} for u in H}
    tiles=defaultdict(list)
    R=[]
    for u in H:
        for z in N[u]&H:
            if rng.randrange(3)==0:R.append((u,z))
            else:tiles[groups[u],groups[z]].append((u,z))
    count=0
    for (i,j),edges in tiles.items():
        X={(x,z):0 for x in M for z in H if groups[z]==j}
        for u,z in edges:
            for x,v in A[u].items():X[x,z]+=w(u,z)*v
        count+=sum(v*S[z].get(x,0) for (x,z),v in X.items())
    for u,z in R:
        p,q=A[u],S[z]
        if len(p)>len(q): p,q=q,p
        count+=w(u,z)*sum(val*q.get(x,0) for x,val in p.items())
    return count,bool(tiles),bool(R)

rng=Random(55321)
tests=nt=nr=0
for n in [4,5,6,7,8,9]:
    keys=list(combinations(range(n),2))
    for k in (range(1<<len(keys)) if n<=5 else range(1000)):
        mask=k if n<=5 else rng.randrange(1<<len(keys))
        ed={e:rng.randrange(-3,4) for i,e in enumerate(keys) if mask>>i&1}
        answer=literal(n,ed)[0]
        for d,t in [(2,1),(3,1),(4,2),(5,3)]:
            totals=solver(n,ed,d,t)
            q,it,ir=routed(n,ed,d,t,rng)
            assert totals[3]==q,(n,ed,d,t,q,totals)
            totals[3]=q
            assert sum(totals)==answer
            tests+=1;nt+=it;nr+=ir
assert min(nt,nr)>500
print(tests,'signed full-cycle comparisons;',nt,nr,'nonempty core and residual controls')

n=Q(785,1000); b=Q(47,100); be=Q(57,100)
W=lambda n,b:n+b+b*b/(4*n)
assert be-b+Q(4,1000)+W(n,b)<Q(143,100)
assert Q(9,4)*be<Q(143,100)
for N,K,J,J2,S in [(18,3,6,8,2),(64,4,8,11,4),(243,9,27,16,9)]:
    edges=[[(g,(i*S+j)%J) for g in range(K) for j in range(S)] for i in range(N)]
    assert all(len(set(e))==K*S for e in edges)
    assert all(len({(g,z) for g,_ in e for z in range(J2)})==K*J2 for e in edges)
    assert sum(sum(J2 for _ in e) for e in edges)==N*K*S*J2
print('rational exponent and exact constructive witness controls PASS')

for G,J,B0 in [(8,10,3),(12,16,4),(27,14,6)]:
    weak_marks=[{((i+s)%G,z) for s in range(B0) for z in range(B0)}
                for i in range(G) for j in range(J)]
    assert all(len(rows)==B0**2 for rows in weak_marks)
    assert all(sum((g,z) in rows for rows in weak_marks)==J*B0
               for g in range(G) for z in range(B0))
print('exact independent weak cap control PASS')
