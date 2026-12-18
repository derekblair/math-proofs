from itertools import combinations, product
from collections import Counter
E=tuple(combinations(range(6),2))[1:]
D=3*2**20
def colours(T,c):
 if isinstance(T,int):
  yield {T:c};return
 for q in (1,2,3):
  if q==c:continue
  for a,b in product(colours(T[0],q),colours(T[1],c^q)):yield a|b
def rank(c):
 Q={}
 for i,(a,b) in enumerate(E):
  k=c[i];u=k<<(2*a)^k<<(2*b)
  while u:
   t=u.bit_length()
   if t not in Q:Q[t]=u;break
   u^=Q[t]
 return len(Q)
def emit(k,s):
 C=[]
 for b in (1,2,3):
  if b==s:continue
  a=b^s
  if not k:
   assert {a,b,s}=={1,2,3}
   C.append((a,b))
  else:
   for c in (b,s):
    assert {a,c,a^c}=={1,2,3}
    C.append((c,b))
 return C
cases=[(8,13,0,9,12,0),(0,8,1,6,13,1)]
import sys
lookup={}
for v in open(sys.argv[1]):
 l=v.split()
 if l and l[0]=='case': lookup[tuple(map(int,l[1:7]))]=int(l[7])
for S in cases:
 a,b,k,d,e,l=S
 tags=[i for i in range(14) if i not in (a,b,d,e)]+[20,21]
 T=(tags[0],tags[-1])
 for x in tags[1:-1]:T=(T,x)
 H=Counter()
 for s in (1,2,3):
  for X in colours(T,s):
   top=0
   for (u,v),(w,z) in product(emit(k,X[20]),emit(l,X[21])):
    top=max(top,rank(X|{a:u,b:v,d:w,e:z}))
   H[top]+=1
 N=sum(H.values());assert N==6144
 failed=N-H[10]
 assert failed*D<=N*lookup[S] and H[10]
 print('literal geometry',S,'adaptive rank histogram',sorted(H.items()))
