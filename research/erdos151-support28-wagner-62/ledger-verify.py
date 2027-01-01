from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement,permutations
from math import comb
from pathlib import Path
from fractions import Fraction
import json,sys
A8=json.loads(Path(sys.argv[1]).read_text())['types']
W,=tuple(t['adj'] for t in A8 if all(v.bit_count()==3 for v in t['adj']))
def bit(v,j):return (v>>j)&1
def nb(m):return [j for j in range(4) if bit(m,j)]
def pair(a,b):return (min(a,b),max(a,b))
def mark(W,I,E,signs=None):
 p=set();D=[v.bit_count() for v in W]
 for J in permutations(range(len(W)),len(I)):
  if signs:
   if any(D[t]!=signs[i] for i,t in zip(I,J)) or any(D[t]!=3 for t in range(len(W)) if t not in J):continue
  if any(bit(E[I[i]],I[j])!=bit(W[J[i]],J[j]) for i,j in combinations(range(len(I)),2)):continue
  U=[u for u in range(len(W)) if u not in J];M={u:sum(1<<i for i,t in zip(I,J) if bit(W[u],t)) for u in U}
  p.add((tuple(sorted(Counter(M.values()).items())),tuple(sorted(Counter(pair(M[x],M[y]) for x,y in combinations(U,2) if bit(W[x],y)).items()))))
 return p
def memoize(S):
 E,H,L=(S[t] for t in ('A','H','L'))
 ext=[]
 for i,C in enumerate(S['type']):
  signs={j:4 if bit(H[i],j) else 2 if bit(L[i],j) else 3 for j in nb(E[i])}
  ext.append(set().union(*(mark(X,nb(E[i]),E,signs) for X in C)))
 ord=[mark(W,nb(m),E) for m in range(16)]
 return E,ext,ord
def system(E,ext,ord,distribution):
 C=Counter(distribution); support=sorted(C); R={}; b=[]; V=[]; bounds=[]
 def row(k,r=0):
  if k not in R:R[k]=len(b);b.append(r)
  else:assert b[R[k]]==r
  return R[k]
 def var(U,D):
  if U:
   V.append({row(k,r):x for k,r,x in D if x})
   bounds.append(U)
 def make_counter(records):
  P=defaultdict(int)
  for k,x in records:P[k]+=x
  return P
 for m in support:
  row(('Pop',m),C[m])
  avail=Counter()
  for t,num in C.items():avail[m&t]+=num
  avail[m]-=1
  for nhood,L in sorted(ord[m]):
   if not all(k<=avail[p] for p,k in nhood):continue
   var(C[m],[(('Pop',m),C[m],1)]+[(('N',m,p),0,-d) for p,d in nhood]+[(('T',m,a,b),0,-d) for (a,b),d in L])
 for i in range(4):
  row(('Ex',i),1)
  want=tuple(sorted(make_counter((m&E[i],q) for m,q in C.items() if bit(m,i)).items()))
  for nhood,L in sorted(ext[i]):
   if nhood==want:
    var(1,[(('Ex',i),1,1)]+[(('E',i,a,b),0,-d) for (a,b),d in L])
 def independent(m):
  return all(not bit(E[x],y) for x,y in combinations(nb(m),2))
 for m,n in combinations_with_replacement(support,2):
  if not independent(m&n):continue
  U=comb(C[m],2) if m==n else C[m]*C[n]
  if not U:continue
  q=m&n; D=make_counter([(('N',m,q),1),(('N',n,q),1),(('Q',m,n),-(3-q.bit_count()))]+[(('E',i,*pair(m&E[i],n&E[i])),1) for i in nb(q)])
  var(U,[(k,0,x) for k,x in D.items()])
 for a,b_,c in combinations_with_replacement(support,3):
  if a&b_&c or any(not independent(x&y) for x,y in [(a,b_),(a,c),(b_,c)]):continue
  U=1
  for x,r in Counter((a,b_,c)).items():U*=comb(C[x],r)
  D=make_counter([(('Q',a,b_),1),(('Q',a,c),1),(('Q',b_,c),1)]+[(('T',m,*pair(m&n,m&p)),1) for m,n,p in [(a,b_,c),(b_,a,c),(c,a,b_)]])
  var(U,[(k,0,x) for k,x in D.items()])
 return V,b,bounds

S=json.loads(next(x.removeprefix('SEED ') for x in Path(sys.argv[2]).read_text().splitlines() if x.startswith('SEED ')))
E,ext,ord=memoize(S)
D=json.loads(Path(Path(sys.argv[2]).stem+'.occ.json').read_text())
C=json.loads(Path(sys.argv[3]).read_text())
seen=set()
for i,certificate in C['dual']:
 assert i not in seen and 0<=i<len(D)
 seen.add(i)
 V,b,u=system(E,ext,ord,D[i])
 y=[Fraction(*x) for x in certificate]
 assert len(y)==len(b)
 gap=sum(t*r for t,r in zip(y,b))-sum(cap*max(0,sum(y[j]*w for j,w in v.items())) for cap,v in zip(u,V))
 assert gap>0,(i,gap)
 print('exact rational certificate',i,'gap',gap)
assert [d for i,d in enumerate(D) if i not in seen]==C['remaining']
Path(Path(sys.argv[2]).stem+'.ledger.json').write_text(json.dumps(C))
print('PASS',len(D),'visibility cases:',len(seen),'rational exclusions;',len(C['remaining']),'SAT inputs')
