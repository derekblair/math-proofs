"""Exact annotated clique-expression URM bijection and bridge-logic audit."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from random import Random

def ed(a,b):return (a,b) if a<b else (b,a)

def evaluate(t):
 op=t[0]
 if op=="v":return {t[1]:t[2]},set()
 if op=="u":
  A,E=evaluate(t[1]);B,F=evaluate(t[2]);assert not set(A)&set(B);return A|B,E|F
 L,E=evaluate(t[1]);a,b=t[2:]
 if op=="r":return {v:(b if x==a else x) for v,x in L.items()},E
 return L,E|{ed(x,y) for x,z in L.items() if z==a for y,w in L.items() if w==b}

def crossmatch(a,b):
 if not a:yield (),a,b;return
 x,*T=a;T=tuple(T)
 for P,L,R in crossmatch(T,b):
  yield P,(x,)+L,R
 for y in b:
  for P,L,R in crossmatch(T,tuple(z for z in b if z!=y)):
   yield (ed(x,y),)+P,L,R

def annotate(t):
 op=t[0]
 if op=="v":yield (),();yield (), (t[1],);return
 if op=="u":
  A,_=evaluate(t[1]);B,_=evaluate(t[2]);L=A|B
  for (M,a),(N,b) in product(annotate(t[1]),annotate(t[2])):
   for P,U,V in crossmatch(a,b):
    W=tuple(sorted(U+V))
    if len({L[x] for x in W})==len(W):yield tuple(sorted(M+N+P)),W
  return
 L,_=evaluate(t)
 for M,W in annotate(t[1]):
  if len({L[x] for x in W})==len(W):yield M,W

def literal_matchings(V,E):
 if not V:yield ();return
 x,*S=V
 yield from literal_matchings(tuple(S),E)
 for y in S:
  if ed(x,y) in E:
   for M in literal_matchings(tuple(z for z in S if z!=y),E):
    yield tuple(sorted((ed(x,y),)+M))

def hassebridge(S,E):
 V={u for a in S for u in a}
 for a,b in S:
  A={a}
  while True:
   T=A|{u for x,y in E if x in V and y in V and (x,y)!=(a,b)
        for p,u in ((x,y),(y,x)) if p in A}
   if T==A:break
   A=T
  if b not in A:return True
 return False

def bridgeformula(M,E):
 return all(hassebridge(S,E) for i in range(1,len(M)+1) for S in combinations(M,i))

def check(t):
 L,E=evaluate(t)
 Match=list(literal_matchings(tuple(sorted(L)),E))
 counts=Counter(frozenset(x for e in M for x in e) for M in Match)
 ref={M for M in Match if counts[frozenset(x for e in M for x in e)]==1}
 assert all(bridgeformula(M,E)==(M in ref) for M in Match)
 annotated=Counter(M for M,W in annotate(t) if not W and set(M)<=E and bridgeformula(M,E))
 assert annotated==Counter({M:1 for M in ref}),(t,E,annotated,ref)
 return len(Match),len(ref)

def term(V,k,R):
 if len(V)==1:t=("v",V[0],R.randrange(k))
 else:
  i=R.randrange(1,len(V));t=("u",term(V[:i],k,R),term(V[i:],k,R))
 if k>1:
  for _ in range(R.randrange(6)):
   a,b=R.sample(range(k),2)
   t=(R.choice(["a","a","r"]),t,a,b)
 return t
R=Random(1490);counts=[];total=0
for n in range(1,10):
 for i in range(50):
  V=list(range(n));R.shuffle(V)
  counts.append(check(term(V,R.randrange(1,5),R)));total+=1
assert all(a>=b for a,b in counts)
print(total,'full clique expressions;',sum(a for a,b in counts),'literal matchings;',sum(b for a,b in counts),'canonically represented URMs')
