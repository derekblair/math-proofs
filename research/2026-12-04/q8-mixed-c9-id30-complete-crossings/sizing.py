from itertools import combinations
from collections import defaultdict,Counter
from math import comb
balls=[(1<<u)|sum(1<<(u^(1<<j)) for j in range(7)) for u in range(128)]
odds={a^b^c for a,b,c in combinations(balls,3) if (a^b^c).bit_count()==16}
assert len(odds)==34048
pairs=defaultdict(list)
for row in open('even16-pair.out'):
 r,x,y=map(int,row.split());pairs[r].append(x|(y<<64))
assert [len(pairs[r]) for r in range(1,8)]==[513,513,217,217,169,169,169]
def bits(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1
def even_shift(A):
 W=set()
 for a,b in combinations(A,2):
  dims=list(bits(a^b))+list(bits(127^(a^b)))
  tab=[a]
  for i in range(1,128):
   lo=i&-i
   tab.append(tab[i^lo]^(1<<dims[lo.bit_length()-1]))
  assert tab[(1<<((a^b).bit_count()))-1]==b
  W.update(sum(1<<tab[x] for x in bits(g)) for g in pairs[(a^b).bit_count()])
 return W
parity=[sum(1<<i for i in range(128) if i.bit_count()%2==j) for j in (0,1)]
neighbors=[sum(1<<(u^(1<<j)) for j in range(7)) for u in range(128)]
logs=[]
for i,row in enumerate(open('markers.in')):
 x0,x1,x2,a,k,l,*v=map(int,row.split())
 assert v[l]==len(v)-l-1
 A=sorted(set(v[:l])^set(v[l+1:]));assert len(A) in (2,4)
 P=sum(1<<j for j in A); d=x0^x1^x2^a
 r=sum(((d>>j)^(d>>k))&1 for j in range(8) if j!=k)
 mu=v[l]%2
 if r<5:continue
 Z={w^P for w in (odds if mu else even_shift(A)) if (w^P).bit_count()==14}
 K=[B for B in Z if (B&parity[0]).bit_count() in (5,9)]
 star_branches=[]
 for B in K:
  S=(B&parity[0]) if (B&parity[0]).bit_count()==5 else (B&parity[1])
  dd=[(neighbors[u]&B).bit_count() for u in bits(S)]
  t=sum(comb(h,5) for h in dd if h>=5)
  assert t<=21
  star_branches.append(t)
 log=(i,r,mu,len(A),len(Z),len(K),sum(s>0 for s in star_branches),sum(star_branches))
 logs.append(log)
 print(*log)
assert len(logs)==38 and Counter(x[1] for x in logs)=={5:30,7:8} and Counter(x[2] for x in logs)=={0:19,1:19}
print('TOTAL',len(logs),*(sum(l[j] for l in logs) for j in range(4,8)))
print('MAX',*(max(l[j] for l in logs) for j in range(4,8)))
