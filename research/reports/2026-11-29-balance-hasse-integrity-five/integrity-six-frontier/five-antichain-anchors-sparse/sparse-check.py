from check import *
from sparse import valid,families,S
@cache
def prof(t):
 return [(counts(t,I,0),counts(t,I,1)) for I in ordpos]
def main():
 for k in (0,1,2,3,4):
  C=Counter(); reps=0
  for c in combinations(S,k):
   t=sum(1<<i for i in c)
   if t!=min(mapped(t,z) for z in maps):continue
   reps+=1
   for m in families(c):
    if m.bit_count()+k<10:continue
    r=list(bits(m))
    if any(not valid(a,b,r) for a,b in combinations(c,2)):continue
    W=[mono(v,a) for (a,_),(_,v) in zip(prof(t),prof(m))]
    Z=sum(W)
    if any(Z<=3*sum(w for I,w in zip(ordpos,W) if I[i]<I[j])<=2*Z for i,j in combinations(range(5),2)):
     C[0]+=1;continue
    q=outside(t,m,Z)
    assert q,(t,m,k)
    C[q]+=1
  print(k,reps,dict(C),flush=True)
main()
