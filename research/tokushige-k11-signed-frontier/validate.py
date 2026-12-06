from pathlib import Path
from collections import Counter
import sys
base,res,split,old,tri,prev,mixed=map(Path,sys.argv[1:])
R={q:int(n) for q,n in map(str.split,res.read_text().splitlines())}
seen={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
for d,f in ((old,'ONE-POSITIVE.tsv'),(old,'PAIR-POSITIVE.tsv'),(tri,'POSITIVE.tsv'),(tri,'TRIPLE-ALL.tsv'),(prev,'FIRST-TWO-COLD.log'),(mixed,'TWO-COLD.log'),(mixed,'SIGNED-COLD.log')):
 for l in (d/f).read_text().splitlines():
  seen.add(l.split()[0])
positive=[l.split() for l in (base/'POSITIVE.tsv').read_text().splitlines()]
cold=[l.split() for l in (base/'COLD.log').read_text().splitlines()]
assert len(positive)==len(cold)==10
new=0
for (q,w,status,t,loops,M,B),p in zip(positive,cold):
 assert p==[q,w,t,M,B] and q not in seen and R[q]==int(w)
 assert status=='yes' and int(loops)>0 and 0<=int(B)<int(M)
 n=list(map(int,q.split(',')));a=list(map(int,t.split(',')))
 assert sum(n)==34 and not(Counter(a)-Counter(n))
 assert sorted(k%3 for k in a) in ([2,2],[1,1,2],[1,1,2,2],[1,2,2,2])
 new+=int(w);seen.add(q);print(q,w,t,M,B,sep='\t')
assert new==76320
print('previous lower',115634430,'new disjoint',new,'certified lower',115634430+new,'uncertified upper',118030185-(115634430+new))
