from build import *
from itertools import product
Y=dict(X)
def ortho(axis):
 live=[m for m in range(8)if not (m>>axis&1) and V[m]]
 U=sum(1<<b for m in live for b in V[m]); a=Counter({m:len(V[m])//9 for m in live})
 H=[]
 for C0 in C:
  if Counter(sig[b]for b in C0)!=a:continue
  d=[sum(1<<j for j,A in enumerate(Y[m]) if all(sum(b in C0 for b in R0)==1 for R0 in A)) for m in live]
  if all(d):H.append((sum(1<<b for b in C0),d))
 total=0;live_choices=[];z=Counter()
 for pick in product(*(range(len(Y[m]))for m in live)):
  RR=[j for j,O in H if all((q>>k)&1 for k,q in zip(pick,O))]
  P={b:[] for b in lowbits(U)}
  for j in RR:
   for b in lowbits(j): P[b].append(j)
  if not all(P.values()):continue
  # exact cover until first witness 
  def solve(U0):
   if not U0:return True
   K=[];best=999
   for b in lowbits(U0):
    good=[j for j in P[b]if j&U0==j]
    if len(good)<best:
     K=good;best=len(K)
     if best<=1:break
   return any(solve(U0^j) for j in K)
  if solve(U):live_choices.append(tuple(zip(live,pick)));z[len(RR)]+=1
  total+=1
 print('axis',axis,'cover attempted',total,'live cases',len(live_choices),'row-hist',dict(z),flush=True)
 return [dict(s)for s in live_choices]
if __name__=='__main__':
 A=[ortho(i)for i in range(3)]
 Q=[]
 for r in product(*(range(len(Y[m]))for m in (0,1,2,4))):
  R=dict(zip((0,1,2,4),r));R.update({m:0 for m in (3,5,6)})
  if all(any(all(R[m]==j for m,j in row.items()) for row in Z)for Z in A):Q.append(R)
 print('ALL ACTIVATED',len(Q),Q)
