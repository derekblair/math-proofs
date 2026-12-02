from pathlib import Path
from rp_fixed import model
import json

def verify(A,B,C,D,n,tree):
 if set(tree)=={'f'}:
  y,z=tree['f']
  assert len(y)==len(B) and len(z)==len(D)
  assert all(type(t) is int for t in y+z) and all(t>=0 for t in z)
  rhs=sum(t*c for t,c in zip(y,B))+sum(t*c for t,c in zip(z,D))
  assert rhs<0
  terms=[(a,r) for a,r in zip(y+z,A+C) if a]
  assert all(sum(a*r[i] for a,r in terms)>=0 for i in range(n))
  return 1,1
 assert set(tree)=={'v','k','l','r'}
 i,k=tree['v'],tree['k']
 assert type(i) is int and 0<=i<n and type(k) is int and k>=0
 row=[0]*n; row[i]=1
 p,u=verify(A,B,C+[row],D+[k],n,tree['l'])
 q,v=verify(A,B,C+[[-a for a in row]],D+[-k-1],n,tree['r'])
 return p+q+1,u+v

tasks=json.loads(Path(__file__).with_name('PROJECTIVE.json').read_text())
assert [tuple(x[:3]) for x in tasks]==[(n,1,10) for n in range(10,28,2)]
out=[]
for N,chi,b,tree in tasks:
 A,B,C,D,n,F,Y=model(N,chi,b)
 # Long-face incidences may be positive for every center
 # color, and are matched to actual wildcard star sectors.
 W=(0,0,0,0,0)
 for color in range(3):
  fcoeff=[f[color+1] if f[0]>=9 else 0 for f in F]
  ycoeff=[-h[W] if z==color else 0 for z,h in Y]
  wf=fcoeff+ycoeff+[0]*(n-len(F)-len(Y))
  assert min(ycoeff)==-3 and wf in A
  if any(fcoeff):
   i=next(i for i,v in enumerate(fcoeff) if v)
   j=next(j for j,v in enumerate(ycoeff,len(F)) if v<0)
   test=[0]*n
   test[i],test[j]=-wf[j],wf[i]
   assert sum(x*y for x,y in zip(wf,test))==0
 nodes,leaves=verify(A,B,C,D,n,tree)
 out.append((N,chi,b,n,nodes,leaves))
 print("N,chi,b; variables, tree nodes, exact leaves:",out[-1])
assert sum(x[-1] for x in out)==490
print("all 9 projective integer systems excluded by",sum(x[-1] for x in out),"verified Farkas leaves")
