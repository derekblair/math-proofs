from itertools import combinations,takewhile
from cap5 import matrices,D

def cls(S,d,r,limit=500):
 L=S[-1];gap={L-x for x in S}
 J=[]
 for w in range(d+1,L+1):
  k=w-d
  if k not in {1,2,*D} or 2*w-d in D:continue
  if r==2 and k>=2:continue # counted as one shared possible two-contact Q outside this bound
  for a in range(L-w+1):J.append((a,a+w,r-2 if k>=2 else 0))
 if len(J)>limit:return None
 OK=[0]*len(J)
 for i,j in combinations(range(len(J)),2):
  a,b,_=J[i];c,e,_=J[j]
  if min(b,e)<=max(a,c) or ((a<=c and e<=b) or (c<=a and b<=e)):continue
  ov=min(b,e)-max(a,c)
  if 2*d-2*ov in gap and 2*(max(b,e)-min(a,c))-2*d not in D:OK[i]|=1<<j
 F=((1<<len(J))-1)
 m=max(1,len(list(takewhile(lambda z:z in gap,(j*d for j in range(1,len(gap)))))))
 # All compatible pairs strictly cross, hence by interval Helly a common gap exists.
 # Therefore the maximum crossing-clique expresses a single-gap upper bound directly.
 best=0
 def go(I,V,U):
  nonlocal best
  best=max(best,V.bit_count()+U)
  while I:
   b=I&-I;I-=b
   i=b.bit_length()-1;a,z,c=J[i]
   go(I&OK[i],V|(1<<a)|(1<<z),U+c)
 go(F,0,0)
 return best*m

def cut(S):
 gap=tuple(sorted(S[-1]-x for x in S));L=S[-1]
 degree={d:max(k for k in range(2,6) if any(d in A for A in matrices(gap,k))) for d in gap[1:]}
 add=0;two=False
 for d,r in degree.items():
  x=cls(S,d,r)
  if x is None:return 10**6
  add+=x
  if r==2 and any(k+d<=L and 2*k+d not in D for k in {2,*D}):two=True
 return add+2*two
if __name__=='__main__':
 for S in [(28,29,30,31,32),(28,29,31,32,62),(60,61,62,63,64)]:
  print(S,cut(S),flush=True)
