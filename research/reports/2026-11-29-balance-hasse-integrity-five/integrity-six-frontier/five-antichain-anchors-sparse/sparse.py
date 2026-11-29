from cat import *
from functools import cache
from itertools import combinations
S=tuple(range(1,32))
def valid(a,b,opp):
 if max((a&~b).bit_count(),(b&~a).bit_count())>1:return True
 return sum(bool(t&(a&~b)) and not t&b for t in opp)>=2 or sum(bool(t&(b&~a)) and not t&a for t in opp)>=2
def families(opp):
 adj=[sum(1<<j for j in S if j>i and valid(i,j,opp)) for i in range(32)]
 def go(left,mask):
  yield mask
  while left:
   x=left&-left;left^=x
   yield from go(left&adj[x.bit_length()-1],mask|x)
 return go((1<<32)-2,0)
if __name__=='__main__':
 for k in range(5):
  C=Counter();reps=0
  for c in combinations(S,k):
   t=sum(1<<i for i in c)
   if t!=min(mapped(t,z) for z in maps):continue
   reps+=1
   for m in families(c):
    r=list(bits(m))
    if any(not valid(a,b,r) for a,b in combinations(c,2)):continue
    C[len(r)]+=1
  print(k,reps,C,sum(z for j,z in C.items() if j+k>=10),flush=True)
