from itertools import combinations,product
from collections import defaultdict
def mask(S):return sum(1<<i for i in S)
def B(X):return [i for i in range(10)if X>>i&1]
def add(x,y):return (x//3+y//3)%3*3+(x%3+y%3)%3
def scale(t,x):return t*(x//3)%3*3+t*(x%3)%3
F=list(range(9))
aff={tuple(sorted((x,add(x,v),add(x,add(v,v)))))for x in F for v in F[1:]}
assert len(aff)==12
Q={T:i for i,T in enumerate(combinations(F,3))if T not in aff}
tables=defaultdict(list)
for t in combinations(F,4):
 if all(q in Q for q in combinations(t,3)):
  I=mask(Q[q]for q in combinations(t,3))
  for q in combinations(t,3):tables[Q[q]].append((I,mask(t)))
def dfs(S):
 if not S:yield ();return
 a=(S&-S).bit_length()-1
 for m,t in tables[a]:
  if m&S==m:
   for P in dfs(S^m):yield (t,*P)
sol={tuple(sorted(L)) for L in dfs(mask(Q.values()))}
print('anchored completions',len(sol))
def maps():
 for U,V in product(F,repeat=2):
  G=[add(scale(x//3,U),scale(x%3,V))for x in F]
  if len(set(G))!=9:continue
  for a in F:yield [add(a,x)for x in G]
first=min(sol)
maps={tuple(p)for p in maps()}
orb={tuple(sorted(mask(p[x]for x in B(t))for t in first))for p in maps}
assert orb==sol
print('one orbit under',len(maps),'affine permutations')

def points(n):
 return [p for p in product(range(3),repeat=n) if next((x for x in p if x),0)==1]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def norm(a):
 z=next((x for x in a if x),0)
 return tuple(z*x%3 for x in a)
P=points(4)
Cap=[i for i,x in enumerate(P)if (x[0]*x[1]+x[2]**2+x[3]**2)%3==0]
dual=[tuple(i for i,x in enumerate(P)if dot(x,P[j])==0)for j in Cap]
L={tuple(sorted([i,j,P.index(norm(tuple((x+y)%3 for x,y in zip(P[i],P[j])))),P.index(norm(tuple((x-y)%3 for x,y in zip(P[i],P[j]))))]))for i,j in combinations(range(40),2)}
assert len(Cap)==10 and len(L)==130
assert all(sum(x in Cap for x in l)<=2 for l in L)
assert all(sum(set(l)<=set(q) for q in dual)<=2 for l in L)
sets=[tuple(j for j,l in enumerate(dual)if i in l)for i in range(40)]
assert sorted(map(len,sets))==[1]*10+[4]*30
D={tuple(sets[i]):i for i in range(40)}
Q1=[tuple(x)for x in D if len(x)==4]
assert len(Q1)==30 and len({p for t in Q1 for p in combinations(t,3)})==120
shared={tuple(sorted(D[q]for q in Q1 if i in q and j in q))for i,j in combinations(range(10),2)}
outside={tuple(sorted((D[a],D[b],*(D[(i,)]for i in set(range(10))-set(a)-set(b)))))for a,b in combinations(Q1,2)if not (set(a)&set(b))}
single=set()
for i in range(10):
 local=[p for p in Q1 if i in p]
 for A in combinations(local,3):
  if any(set(a)&set(b)!={i}for a,b in combinations(A,2)):continue
  single.add(tuple(sorted((D[(i,)],*(D[a]for a in A)))))
assert len(shared)==45 and len(outside)==45 and len(single)==40 and shared|outside|single==L
N2=[set(i for i,x in enumerate(P)if dot(x,a)==0)for a in P]
assert all(sum(set(l)<=q for q in N2)==4 for l in L)
print('PG(3,3) exact cap: 10, incidence profiles 10+30, three line types 45+40+45; full plane set 40')

# Enumerate all labelled STS(9), independently of the SQS extension search.
keys={p:i for i,p in enumerate(combinations(range(9),2))}
TT=defaultdict(list)
for t in combinations(range(9),3):
 I=mask(keys[p]for p in combinations(t,2))
 for p in combinations(t,2):TT[keys[p]].append((I,t))
def sts(need):
 if not need:yield ();return
 for edge,t in TT[(need & -need).bit_length()-1]:
  if edge & need==edge:
   for r in sts(need^edge):yield (t,*r)
all_sts={tuple(sorted(t))for t in sts((1<<36)-1)}
from itertools import permutations
canon={tuple(sorted(tuple(sorted(p[x]for x in T))for T in aff))for p in permutations(range(9))}
assert len(all_sts)==840 and canon==all_sts
for T in all_sts:
 par=[R for R in combinations(T,3)if len(set(sum(R,())))==9]
 assert len(par)==4 and set(sum(par,()))==set(T)
print('840 labelled STS(9), all affine and with unique parallel resolution')
