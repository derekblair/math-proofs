from model import K,cases as globe,w
from disk_model import cases as disk
from pathlib import Path
from fractions import Fraction as F
from scipy.optimize import linprog
from math import lcm
import json,sys,numpy as np
T={k:[] for k in K}
for r in Path("REAL.log").read_text().splitlines():
 if ' centered ' in r:k=int(r.split()[0]);continue
 wds=list(map(int,r.split(':')[0].split()))
 assert len(wds)==k and not(set(wds)-set(K))
 T[k].append([wds.count(x) for x in K])
M=len(K); P=[np.array(T[k],dtype=np.int64) for k in K]
def rowset(A,J):
 L=[A[:,M*M:].T]
 for i,k in enumerate(K):
  W=A[:,i*M:(i+1)*M]
  V=P[i][sorted(J[i])]@W.T
  assert np.all(V%k==0)
  L.append(V//k)
 return np.vstack(L)
def exact(A,r,sol,usize):
 for den in (128,3000,300000,10000000):
  p=[F(float(x)).limit_denominator(den) if abs(x)>1e-10 else F(0) for x in sol]
  if any(x<0 for x in p[:usize]):continue
  rhs=sum(int(y)*x for x,y in zip(p,r))
  if rhs>=0:continue
  ds=lcm(*(x.denominator for x in p))
  whole=[int(x*ds)for x in p]
  if sum(map(abs,whole))*max(5,int(abs(A).max()))*17>=2**62: continue
  C=np.array(whole,dtype=np.int64)@A
  if min(C[M*M:])<0:continue
  if any(np.min(P[i]@C[i*M:(i+1)*M])<0 for i in range(M)):continue
  if rhs>-1:p=[-x/rhs for x in p]
  return [[i,str(x)]for i,x in enumerate(p) if x]
def one(tag,U,B,E,V):
 A=np.asarray(U+E,dtype=np.int64); rhs=np.array(B+V); m=len(U); lim=[(0,None)]*m+[(None,None)]*len(E)
 J=[{0,len(t)-1} for t in P]; tries=0
 for seed in (None,1,2,13,79):
  count=len(B)+len(V)
  c=np.zeros(count) if seed is None else np.r_[np.random.default_rng(seed).integers(1,90,m),np.zeros(len(E))]
  for loop in range(35):
   C=rowset(A,J)
   sol=linprog(c,A_ub=np.vstack((-C,rhs)),b_ub=np.r_[np.zeros(len(C)),-1.0],bounds=lim,method='highs')
   if sol.status==2:
    print('OPEN',tag, 'subset columns',len(C),file=sys.stderr,flush=True)
    return None
   if not sol.success:break
   vals=sol.x@A
   advanced=False
   for i,PP in enumerate(P):
    V2=PP@vals[i*M:(i+1)*M]
    chosen=np.argpartition(V2,min(12,len(V2)-1))[:12]
    for h in chosen:
     if V2[h]<-1.e-8 and int(h) not in J[i]:J[i].add(int(h));advanced=True
   tries+=1
   if not advanced:
    w=exact(A,rhs,sol.x,m)
    if w is not None:return w
    break
 print('NEEDS EXACT',tag,tries,file=sys.stderr,flush=True)
 return None
mode=sys.argv[1]; parity=int(sys.argv[2]) if len(sys.argv)>2 else 0;npar=int(sys.argv[3])if len(sys.argv)>3 else 1
if mode=='disk':gen=disk()
else:gen=((t,U+[[-x for x in w]], B+[-26], E,V) for t,U,B,E,V in globe())
for i,(t,U,B,E,V) in enumerate(gen):
 if i%npar!=parity:continue
 if i%40==parity:print('at',mode,i,file=sys.stderr,flush=True)
 v=one(t,U,B,E,V)
 if v is not None:print(json.dumps([t,v],separators=(',',':')),flush=True)
print('DONE',mode,i+1,file=sys.stderr,flush=True)
