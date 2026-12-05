from fractions import Fraction as F
from itertools import combinations
from collections import Counter
import random

def ed(p):
    return frozenset(tuple(sorted(uv)) for uv in zip(p,p[1:]))

def cycle_square(m):
    I=frozenset((i,j) for i in range(m) for j in range(i+1,min(m,i+3)))|{(0,m-1)}
    a=(list(range(0,m,2))+list(range(1,m,2))[::-1],list(range(m-2,-1,-1))+[m-1])
    b1=list(range(m-2))+[m-1,m-2]
    if m%2==0:
        b2=list(range(1,m-2,2))+list(range(m-2,-1,-2))+[m-1]
        c=(list(range(m)),list(range(m-2,-1,-2))+list(range(m-1,0,-2)))
    else:
        b2=list(range(1,m-1,2))+list(range(m-3,-1,-2))+[m-1]
        c=(list(range(m-3))+[m-2,m-3,m-1],
           list(range(1,m-3,2))+list(range(m-3,-1,-2))+[m-1,m-2])
    return I,[a,(b1,b2),c]

def matchings(P):
    return [[{P[0],v},set(P)-{P[0],v}] for v in P[1:]]

def meredith():
    I={(i,j) for i in range(4) for j in range(4,7)}
    R=[]
    for A,B in matchings(list(range(4))):
        a,b=sorted(A);c,d=sorted(B)
        R.append(([a,4,c,5,d,6,b],[c,6,a,5,b,4,d]))
    return I,R

def proof(I,R):
    N=len(I)//2+1
    P=sorted(v for v in range(N) if sum(v in e for e in I)==3)
    assert len(P)==4
    for v in set(range(N))-set(P): assert sum(v in e for e in I)==4
    M={}
    for (a,b),(A,B) in zip(R,matchings(P)):
        assert len(a)==len(b)==N and set(a)==set(b)==set(range(N))
        assert {a[0],a[-1]}==A and {b[0],b[-1]}==B
        assert ed(a).isdisjoint(ed(b)) and ed(a)|ed(b)==I
        M[frozenset(A)]=ed(a);M[frozenset(B)]=ed(b)
    return M

for m in range(4,257): proof(*cycle_square(m))
M=proof(*meredith())

# Doubled Petersen: deterministic exact 640 automorphisms, two extremizers.
E = [(0,1),(0,4),(0,5),(0,5),(1,2),(1,6),(1,6),(2,3),(2,7),(2,7),(3,4),(3,8),(3,8),(4,9),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)]
P={e:[i for i,f in enumerate(E) if e==f] for e in E}
Q=[v for v in P.values() if len(v)==2]
A=[set() for _ in range(10)]
for a,b in E:A[a].add(b);A[b].add(a)
def ham(seq):
    if len(seq)==10:return not 0 in A[seq[-1]]
    return all(ham(seq+[v]) for v in A[seq[-1]]-set(seq))
assert ham([0])
assert min(sum(((s>>a)^(s>>b))&1 for a,b in E) for s in range(1,1023))==4
D=Counter()
for j in range(5):
    for k in range(4):
        for bits in range(32):
            def f(v):
                return 5*((v//5+k)%2)+((2**k*v+j)%5)
            pi=[-1]*20
            for e,inds in P.items():
                iout=P[tuple(sorted(map(f,e)))]
                if len(iout)==2 and (bits>>Q.index(inds))&1:iout=iout[::-1]
                for x,y in zip(inds,iout):pi[x]=y
            for z,w in ((64025,F(1,4)),(169274,F(3,4))):
                D[sum(1<<pi[i] for i in range(20) if (z>>i)&1)]+=w/640
assert len(D)==200 and sum(D.values())==1
assert all(sum(w for z,w in D.items() if (z>>i)&1)==F(9,20) for i in range(20))
ports=[[i for i,e in enumerate(E) if v in e] for v in range(10)]
I=frozenset((i,j) for i in range(4) for j in range(4,7))
links=[(7*a+ports[a].index(i),7*b+ports[b].index(i)) for i,(a,b) in enumerate(E)]
base=set(links)|{(7*v+a,7*v+b) for v in range(10) for a,b in I}
rng=random.Random(287)
for target in (F(9,20),F(1,9)):
    dist=Counter({z:w*target/F(9,20) for z,w in D.items()});dist[0]+=1-sum(dist.values())
    marg=Counter(); literal=0
    for z,w in dist.items():
        kept={e for i,e in enumerate(links) if not(z>>i)&1}
        for v in range(10):
            sig=frozenset(j for j,i in enumerate(ports[v]) if not(z>>i)&1)
            assert len(sig) in (2,4)
            kept.update((7*v+a,7*v+b) for a,b in (I if len(sig)==4 else M[sig]))
        for e in base-kept:marg[e]+=w
        A=[set() for _ in range(70)]
        for u,v in kept:A[u].add(v);A[v].add(u)
        assert all(len(X) in (2,4) for X in A)
        stack=[0];tour=[]
        while stack:
            v=stack[-1]
            if not A[v]:tour.append(stack.pop());continue
            u=A[v].pop();A[u].remove(v);stack.append(u)
        assert len(tour)==len(kept)+1
        visits=Counter(tour[:-1]);once=set();labels=[rng.randrange(2) for _ in range(70)];cycle=[]
        for v in tour[:-1]:
            i=labels[v]
            if visits[v]==1:cycle.extend([(v,i),(v,1-i)])
            else:
                cycle.append((v,i if v not in once else 1-i));once.add(v)
        assert len(cycle)==len(set(cycle))==140
        assert all(a==b or (min(a,b),max(a,b)) in base for (a,s),(b,t) in zip(cycle,cycle[1:]+cycle[:1]))
        literal+=1
    assert all(marg[e]==target for e in base)
    print('Meredith: exact p',target,'edges',len(base),'literal expanded cycles',literal)
print('Cycle-square poles checked',253,'paired path witnesses',759)
