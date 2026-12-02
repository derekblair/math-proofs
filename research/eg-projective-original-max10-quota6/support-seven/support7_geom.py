from geom import *
from glue_native import _hit,ctypes
A,Q=json.load(open('support7-caps.json'))
A={tuple(x) for x in A};remap=lambda x:0 if x==10 else 1+x
R0=[tuple(x) for x in Q[0]]
D=(10,)*8
R=[tuple(remap(x) for x in w) for w in R0]
fixed={i for i,w in enumerate(R0) if w in A}
opts=[i for i,w in enumerate(R0) if i not in fixed and 10 not in w]
K=Counter()
for bits in product((0,1),repeat=len(opts)):
 fill=fixed|{i for i,b in zip(opts,bits) if b}
 S=[[(i,j) for i,w in enumerate(R) if i not in fill for j,a in enumerate(w) if a==t] for t in range(8)]
 deg=(7,*([5]*7))
 for P in product(*[list(compositions(10-deg[t],len(seats))) for t,seats in enumerate(S)]):
  L={k:v for Z,B in zip(S,P) for k,v in zip(Z,B)}
  G,F,C=patch(R,L,fill,D)
  assert len(G)<64
  Z=(ctypes.c_uint64*len(G))(*(sum(1<<w for w in row) for row in G))
  K['tested']+=1
  if not _hit(len(G),Z,0):
   K['survive']+=1
   if K['survive']==1:print('EXAMPLE',fill,L,flush=True)
 print('stage',bits,K,flush=True)
print(K,flush=True)
assert K=={'tested':1383596}
