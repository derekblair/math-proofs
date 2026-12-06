from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
b,res,split,old,tri,prev=map(Path,sys.argv[1:])
remaining={q:int(w) for q,w in map(str.split,res.read_text().splitlines())}
whole={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
for d,f in ((old,'ONE-POSITIVE.tsv'),(old,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv')):
  for l in (d/f).read_text().splitlines():
    q,w,*_=l.split()
    assert q not in whole and remaining[q]==int(w)
    whole.add(q)
assert len(whole)==160 and sum(remaining.values())-sum(remaining[q] for q in whole)==2729205
def prevrows(path):
  return {q:int(L) for q,N,R,A,L in (l.split() for l in path.read_text().splitlines()[:-2])}
lower=prevrows(prev/'SCOPE.log')
assert len(lower)==6 and sum(lower.values())==151038
a=[l.split('\t') for l in (b/'INDEPENDENT-NEXT.log').read_text().splitlines()[:12]]
at=[l.split('\t') for l in (b/'independent-next.tsv').read_text().splitlines()[1:]]
p=[l.split() for l in (b/'TWO-SCOPE.log').read_text().splitlines()]
s=[l.split() for l in (b/'TWO-COLD.log').read_text().splitlines()]
assert len(a)==len(at)==len(p)==len(s)==12
n=0;used=set(whole)|set(lower)
for (i,q,t,k,N,A,*_), rr, root, (sq,w,st,m,z,sk) in zip(a,at,p,s):
  assert i.isdigit() and [i,q,t,k,N,A]==rr[:6] and [q,t,k,N,A]==[root[0],root[2],root[3],root[4],root[5]]
  assert q==sq and t==st and k==sk and int(k)==1+int(9*Fraction(int(z),int(m)))
  assert q not in used and int(w)==remaining[q]
  got=max(0,remaining[q]+int(A)-int(N))
  assert got==int(root[6]) and got>0
  used.add(q);n+=got
  print('two',q,N,w,A,got,sep='\t')
assert n==154548
z=0;ss=set()
for q,w,t,m,bound in map(str.split,(b/'SIGNED-COLD.log').read_text().splitlines()):
  assert q not in whole and q not in ss and 0<=int(bound)<int(m) and int(w)==remaining[q]
  assert q not in used or q in lower
  hs=Counter(map(int,q.split(','))); ts=Counter(map(int,t.split(',')))
  assert not (ts-hs) and sorted(x%3 for x in map(int,t.split(','))) in ([1,2,2,2],[1,1,2,2])
  got=int(w)-lower.get(q,0)
  assert got>0
  print('signed',q,w,lower.get(q,0),got,sep='\t')
  ss.add(q);z+=got
assert len(ss)==3 and z==27864
print(n,z,n+z,115452018+n+z,118030185-(115452018+n+z),sep='\t')
