from itertools import combinations,product
from profile import trace,minus,key
from functools import lru_cache
from collections import Counter
W=('20101201021021210210102102120121','10101201210102102012102101020120')
P=tuple(p for p in combinations(range(32),2) if p[0]%2==p[1]%2)
prime=(3,5,7,11,13,17,19,23,29,31,37,41,43)
class Field:
 def __init__(self,p,co):
    self.p=p;self.m=len(co);q=p**self.m; self.q=q
    ds=[tuple(i//p**k%p for k in range(self.m)) for i in range(q)]
    def n(v):return sum((x%p)*p**k for k,x in enumerate(v))
    self.add=tuple(tuple(n(tuple(x+y for x,y in zip(u,v))) for v in ds) for u in ds)
    def mm(u,v):
     r=[0]*(2*self.m-1)
     for i,x in enumerate(u):
      for j,y in enumerate(v):r[i+j]+=x*y
     for i in range(len(r)-1,self.m-1,-1):
      for j,x in enumerate(co):r[i-self.m+j]-=r[i]*x
     return n(r[:self.m])
    self.mul=tuple(tuple(mm(u,v) for v in ds) for u in ds)
    self.inv=(0,)+tuple(self.mul[x].index(1) for x in range(1,q))
    self.neg=tuple(u.index(0) for u in self.add)
    assert all(self.inv[1:])
F=[Field(p,(0,)) for p in prime]+[Field(3,(1,0)),Field(3,(1,-1,0)),Field(5,(-2,0))]
def core(f,k,lam,w):
    T,S,a,b=[(1,lam,1,0),(lam,1,0,1),(lam,lam,1,0)][k]
    M=(1,T,S);C=(0,a,b)
    out=[]
    for x in range(f.q):
       y=x; vs=[]
       for j,z in enumerate(w):
           z=int(z);vs.append(y)
           if j%2:y=f.mul[f.inv[M[z]]][f.add[y][f.neg[C[z]]]]
           else:y=f.add[f.mul[M[z]][y]][C[z]]
       assert y==x
       out.append(sum(1<<i for i,(u,v) in enumerate(P) if vs[u]==vs[v]))
    return tuple(dict.fromkeys(out))
catalog=[]
for k in range(3):
 D={}
 for f in F:
  for lam in range(2,f.q):
   sig=tuple(core(f,k,lam,w) for w in W)
   D[sig]=(f.q,lam)
 catalog.append(list(D.items()))
print('small unique spectra',list(map(len,catalog)),flush=True)
def good(A,B,C):
 for i in range(2):
  aa,bb,cc=A[i],B[i],C[i]
  if not aa[0]&bb[0]&cc[0]:return True
 for i in range(2):
  aa,bb,cc=A[i],B[i],C[i]
  if any(not a&b&c for a,b,c in product(aa,bb,cc)):return True
 return False
if __name__=='__main__':
 bad=[];count=0
 for A,a in catalog[0]:
  for B,b in catalog[1]:
   for C,c in catalog[2]:
     if not good(A,B,C):bad.append((a,b,c))
     count+=1
 print('all small triples',count,'failed',len(bad),bad[:15],flush=True)
