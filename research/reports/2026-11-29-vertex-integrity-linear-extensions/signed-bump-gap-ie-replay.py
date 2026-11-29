from itertools import combinations
from functools import cache
from math import factorial,prod
from random import Random

def direct(words,first,last,bad):
 total=sum(words);q=len(words)
 @cache
 def go(cur,prev):
  i=sum(cur)
  if i==total:return int(prev==last)
  ans=0
  for k,j in enumerate(cur):
   if j==words[k]:continue
   x=(k,j)
   if i==0 and x!=first:continue
   if i==total-1 and x!=last:continue
   if (prev,x) in bad:continue
   ans+=go(cur[:k]+(j+1,)+cur[k+1:],x)
  return ans
 return go((0,)*q,(-1,-1))

def moment(words,first,last,bad):
 q=len(words);total=sum(words);s=0
 B=list(bad)
 for mask in range(1<<len(B)):
  selected={B[j] for j in range(len(B)) if mask>>j&1}
  blocks=[[] for _ in words]
  for i,n in enumerate(words):
   for j in range(n):
    x=(i,j)
    if ( (i,j-1),x) in selected:blocks[i][-1].append(x)
    else:blocks[i].append([x])
  i,j=first;k,l=last
  if not (blocks[i][0][0]==first and blocks[k][-1][-1]==last):continue
  if i==k and len(blocks[i])==1:
   if sum(bool(z) for z in blocks)>1:continue
   value=1
  else:
   rem=[len(z) for z in blocks]
   rem[i]-=1;rem[k]-=1
   value=factorial(sum(rem))//prod(factorial(z) for z in rem)
  s+=(-1)**mask.bit_count()*value
 return s

R=Random(337103)
large=0
for t in range(4000):
 q=R.randrange(2,6)
 words=tuple(R.randrange(1,4) for _ in range(q))
 first=(R.randrange(q),0); i=R.randrange(q);last=(i,words[i]-1)
 if first==last:continue
 bad={((k,j),(k,j+1)) for k,n in enumerate(words) for j in range(n-1) if R.randrange(2)}
 e=direct(words,first,last,bad)
 v=moment(words,first,last,bad)
 assert e==v,(words,first,last,bad,e,v)
 large+=sum(words)>=2*max(words)+1
print('4000 seeded proposals, large-gap checks:',large)
