"""Independent GF(2) kernel search from square incidence, not the primary projection rows."""
from itertools import combinations
from collections import Counter
from pathlib import Path
S=[(v,i,j) for v in range(128) for i,j in combinations(range(7),2) if not v&(1<<i|1<<j)]
C={tuple(sorted((0,1<<i))) for i in range(5)}|{(32,96),(64,96)}
def four(s):
 v,i,j=s;z=v^(1<<i);w=v^(1<<j);t=v^(1<<i)^(1<<j)
 return ((v,z),(v,w),(z,t),(w,t))
D={s for s in S if len(set(four(s))&C)%2}
assert len(D)==20
ordered=sorted(D)+sorted(set(S)-D)
ix={t:i for i,t in enumerate(ordered)}
rows=[]
for v in range(128):
 for I in combinations(range(7),3):
  if any(v>>i&1 for i in I):continue
  row=0
  for j in I:
   i,k=sorted(set(I)-{j})
   row^=1<<ix[v,i,k]; row^=1<<ix[v^(1<<j),i,k]
  rows.append(row)
# Solving D columns by full row reduction against independent reverse cube order.
r=0
for col in reversed(range(20)):
 cand=next((j for j in range(r,len(rows)) if rows[j]>>col&1),None)
 if cand is None:continue
 rows[r],rows[cand]=rows[cand],rows[r]
 for j in range(r+1,len(rows)):
  if rows[j]>>col&1:rows[j]^=rows[r]
 r+=1
H=tuple(sorted(set(x>>20 for x in rows[r:] if x),key=lambda w:(w.bit_count(),w)))
n=len(S)-20
cols=[sum(1<<j for j,row in enumerate(H) if row>>i&1) for i in range(n)]
res=set()
def dfs(w,available,syndrome,weight):
 if not syndrome:res.add(w);return
 if weight==7:return
 opts=[]
 while syndrome:
  lb=syndrome&-syndrome;syndrome^=lb
  a=H[lb.bit_length()-1]&available
  if not a:return
  opts.append(a)
 union=0;lower=0
 for a in sorted(opts,key=lambda a:a.bit_count()):
  if not union&a:union|=a;lower+=1
 if lower+weight>7:return
 a=min(opts,key=lambda a:(a.bit_count(),-a))
 synd=0
 x=w
 while x:
  b=x&-x;x^=b;synd^=cols[b.bit_length()-1]
 while a:
  b=1<<(a.bit_length()-1);a^=b;available^=b
  dfs(w|b,available,synd^cols[b.bit_length()-1],weight+1)
for i in reversed(range(n)):
 dfs(1<<i,(1<<n)-(1<<(i+1)),cols[i],1)
print('independent candidate counts',sorted(Counter(a.bit_count() for a in res).items()))
orig={sum(1<<int(i) for i in l.split()[1:]) for l in Path('k2.out').read_text().splitlines()}
def closure(P):
 r={0};q=[0]
 while q:
  u=q.pop()
  for v in P:
   if u&v==0 and u.bit_count()+v.bit_count() <=7 and u|v not in r:
    r.add(u|v);q.append(u|v)
 return r
assert closure(orig)==closure(res)
print('independent same full solution supports through weight7',len(closure(res)))
