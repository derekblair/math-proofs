from pathlib import Path
from collections import Counter
import sys
remainder,groups,*ledgers=sys.argv[1:]
r={}
for x in Path(remainder).read_text().splitlines():
 q,m=x.split();r[q]=int(m)
for x in Path(groups).read_text().splitlines():
 if x and x[0].isdigit():
  q,_,n,_,_=x.split()
  r[q.rstrip(',')]-=int(n)
for p in ledgers:
 for s in Path(p).read_text().splitlines():
  if not s or not s[0].isdigit():continue
  i,q,d,j,op,N,passes,raw,prior,net,fail,flag=s.split()
  if flag=='1' and int(net):
   r[q]-=int(net)-{307:4752,521:1566}.get(int(i),0)
assert min(r.values())>=0 and sum(r.values())==3770586
r={q:n for q,n in r.items() if n}
by=Counter()
for q,n in r.items():
 s=list(map(int,q.split(',')))
 by[(len(s),s.count(1))]+=n
print(len(r),sum(r.values()))
print(by.most_common(12))
with open('FINAL-REMAINING.tsv','w') as f:
 for q,n in sorted(r.items(),key=lambda a:(-a[1],a[0])):
  print(q,n,sep='\t',file=f)
print(*Path('FINAL-REMAINING.tsv').read_text().splitlines()[:20],sep='\n')
