from pathlib import Path
from model import model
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

tasks=json.loads(Path(__file__).with_name('CERTIFICATES.json').read_text())
assert [tuple(x[:3]) for x in tasks]==([(n,1,6) for n in range(10,40,2)]
                                     +[(n,0,4) for n in range(14,35,2)])
out=[]
for N,chi,b,tree in tasks:
 A,B,C,D,n,_,_=model(N,chi,b)
 nodes,leaves=verify(A,B,C,D,n,tree)
 out.append((N,chi,b,n,nodes,leaves))
 print("N,chi,b; variables, tree nodes, exact leaves:",out[-1])
assert sum(x[-1] for x in out)==27
print("all 26 integer systems excluded by 27 verified Farkas leaves")
