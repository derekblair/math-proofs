"""Independent least-uncovered-point certificate for the no-fourth-class result."""
from signature import Fixed,read,lowbits,bit
from collections import Counter
W,T,A,B=read('THREE-WITNESS.json')
F=Fixed(T,A)
S=sorted(F.sigs)
C=F.classes(range(117))
hist=Counter(tuple(sum(tuple(F.tags[b])==s for b in R)for s in S)for R in C)
assert len(C)==106
for q in ((0,3,0,3,3),(1,2,2,2,2)):
 assert hist[q]==0
 sm=[sum(bit(i)for i in F.sigs[s])for s in S];sg=[S.index(tuple(F.tags[b]))for b in range(117)]
 def rec(U,P,deg):
  if P==0:return int(not any(deg))
  s=next(lowbits(P)); count=0
  for b in lowbits(U&F.P[s]):
   d=sg[b]
   if not deg[d]:continue
   Q=U&~F.same[b]
   g=list(deg);g[d]-=1
   if g[d]==0:Q&=~sm[d]
   count+=rec(Q,P^F.TM[b],g)
  return count
 assert rec(sum(sm[i]for i,d in enumerate(q)if d),(1<<27)-1,q)==0
 print('forbidden target signature',q,'zero admissible classes')
print(len(C),'total support-compatible parallel classes; signature order',S)
