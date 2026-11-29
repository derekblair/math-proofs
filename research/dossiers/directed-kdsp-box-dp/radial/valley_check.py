"""Exact support admissibility for phase scores after named finite defects."""
from radial_check import data,is_cyclic
from all_three_support import realize

def recognize(E,R,Z=frozenset()):
 old=[set((u,v) for u,v in es if u not in Z and v not in Z) for es in E]
 mono=[]
 for es in old:
  I={u for u,v in es if R[v]<R[u]}
  while True:
   J=I|{u for u,v in es if v in I}
   if I==J:break
   I=J
  if any(R[u]<R[v] and v in I for u,v in es):return None
  assert all(not(v in I and u not in I) for u,v in es)
  mono.append(I)
 levels=[set((u,v) for u,v in es if R[u]==R[v] and (u in I)==(v in I))
   for es,I in zip(old,mono)]
 if is_cyclic(levels,len(R)):return None
 return mono

for N in (3,5,7,9,12,20,35):
 P,Q,G,T,s,t,*_=realize(N)
 pi,E=data(G,[s(i) for i in range(3)],[t(i) for i in range(3)])
 R=[max(z)-min(z) for z in pi];Z=set(range(3*N,len(G)))
 assert len(Z)==15
 r=recognize(E,R,Z)
 assert r is not None
 E0=[{(u,v) for u,v in es if u not in Z and v not in Z} for es in E]
 assert all(len(es)==N-1 and all(R[u]>R[v] for u,v in es) for es in E0)
 for i,j in ((0,1),(0,2),(1,2)):
  assert len({p[i]-p[j] for p in P})==3*N
 print(N,'exceptions',len(Z),'surviving edges',sum(map(len,E0)))
