"""Independent finite attack; floating MILP infeasibility is not a certificate."""
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix

row=int(sys.argv[1]);secs=float(sys.argv[2])
_,aa,nn,zz,_=Path("rank7-short-orbits.log").read_text().splitlines()[row].split()
A=int(aa,16);Z=int(zz,16)
sites=[x for x in range(128) if A>>x&1]
desired=[bool(Z>>y&1) for y in range(128)]
H=np.array([[1-2*((x&y).bit_count()&1) for x in range(128)] for y in range(128)])
# p_x, n_x: disjoint physical signs; r_y, s_y: disjoint nonzero
# ternary residues; k_y: quotient in the exact equality H(p-n)=3k+r-s.
m=lil_matrix((1+128+127+128+128+1,640),dtype=np.int16)
lo=[];hi=[]
def add(terms,a,b):
 i=len(lo)
 for j,v in terms:m[i,j]=v
 lo.append(a);hi.append(b)
add([(x,1) for x in range(256)],21,21)
for x in range(128):add([(x,1),(128+x,1)],0,1)
for y in range(1,128):
 a=abs(sum(int(H[y,x]) for x in sites));c=11-a
 assert c>=0 and c%2
 idx=[x for x in range(128) if H[y,x]==-1]
 add([(t,1) for x in idx for t in (x,128+x)],(21-c)//2,(21+c)//2)
for y in range(128):
 add([(x,int(H[y,x])) for x in range(128)]+[(128+x,-int(H[y,x])) for x in range(128)]+[(256+y,-1),(384+y,1),(512+y,-3)],0,0)
 add([(256+y,1),(384+y,1)],0,1)
add([(i+y,-2 if desired[y] else 1) for y in range(128) for i in (256,384)],-np.inf,12-2*sum(desired))
lb=np.r_[np.zeros(512),np.full(128,-7.)];ub=np.r_[np.ones(512),np.full(128,7.)]
lb[0]=ub[0]=1;lb[128]=ub[128]=0
res=milp(np.zeros(640),integrality=np.ones(640),bounds=Bounds(lb,ub),constraints=LinearConstraint(m.tocsr(),lo,hi),options={"time_limit":secs})
print("row",row,"status",res.status,"nodes",getattr(res,"mip_node_count",None),res.message,flush=True)
if res.x is not None:
 b=[(x,1 if round(res.x[x]) else -1) for x in range(128) if round(res.x[x]) or round(res.x[128+x])]
 ok=len(b)==21 and b[0]==(0,1)
 if ok:
  caps=[abs(sum(int(H[y,x]) for x in sites))+abs(sum(int(H[y,x]) for x,_ in b)) for y in range(1,128)]
  defect=sum((0 if sum(v*int(H[y,x]) for x,v in b)%3 else 2) if desired[y]
      else int(bool(sum(v*int(H[y,x]) for x,v in b)%3)) for y in range(128))
  print("integer witness",max(caps),defect,b,flush=True)
  assert max(caps)<=11 and defect<=12
 print("candidate validity",ok,flush=True)
