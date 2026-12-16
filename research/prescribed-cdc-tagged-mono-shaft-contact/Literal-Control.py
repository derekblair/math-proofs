from functools import cache
from itertools import product
L=(0,2,1,3);C=(0,3,1,2);tau=(0,1,3,2)
M=[[sum(m[(z>>(2*i))&3]<<(2*i) for i in range(5)) for z in range(1024)] for m in [L,C]]
@cache
def ts(m):
 if m&(m-1)==0:return [m.bit_length()-1]
 a=(m-1)&m;t=[]
 while a:
  b=m^a
  if a<b:t += list(product(ts(a),ts(b)))
  a=(a-1)&m
 return t
@cache
def loads(t,c):
 if isinstance(t,int):return {(c<<(2*t),c if t==0 else 0)}
 out=set()
 for a in (1,2,3):
  if a==c:continue
  for (x,u),(y,v) in product(loads(t[0],a),loads(t[1],a^c)):out.add((x^y,u^v))
 return out
T=ts(31);A={t:[sorted(loads(t,c)) for c in (2,3)] for t in T}
lo=256;neg=0;H={}
for t,s in product(T,T):
 F=set()
 for q in (0,1):
  for x,u in A[t][q]:
   if u==2:continue
   F.update(x^y for y,_ in A[s][1-q])
 k=len(F);H[k]=H.get(k,0)+1
 if k<lo:low=(t,s,k);lo=k
 if k<=128:neg+=1
print(len(T),lo,low,neg, sorted(H.items())[:10])
