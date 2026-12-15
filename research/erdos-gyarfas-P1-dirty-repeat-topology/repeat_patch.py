from collections import Counter
BAD={4,8,16,32,64}
BASE={tuple(sorted((i,(i+1)%9)))for i in range(9)}|{(0,9),(3,9),(6,9)}
# Rim single arcs 1--2 and 4--5 are on different P1 pentagons.
def core(p,q,twisted):
 E=set(BASE)
 def path(a,b,n,N):
  v=[a]+list(range(N,N+n-1))+[b]
  E.update(tuple(sorted((x,y)))for x,y in zip(v,v[1:]))
  return N+n-1
 ends=((1,4),(2,5)) if twisted else ((1,5),(2,4))
 n=path(*ends[0],p,10)
 n=path(*ends[1],q,n)
 return n,E
def G(n,E):
 H={v:set() for v in range(n)}
 for a,b in E:H[a].add(b);H[b].add(a)
 return H
def C(H):
 R=Counter()
 for root in H:
  def walk(v,t):
   for w in H[v]:
    if w==root and len(t)>=3 and t[1]<v:R[len(t),9 in t]+=1
    elif w>root and w not in t:walk(w,t+(w,))
  walk(root,(root,))
 return R
def core_ok(p,q,twisted):
 n,E=core(p,q,twisted)
 for l,k in C(G(n,E)):
  if any(l+k<=x<=l+2*k for x in BAD):return False
 return True
def original(p,q,twisted):
 n,E=core(p,q,twisted)
 ne=sorted(a+b-9 for a,b in E if 9 in (a,b))
 assert ne==[0,3,6]
 E={e for e in E if 9 not in e}
 T=(9,n,n+1)
 for i,v in enumerate(T):
  E.add(tuple(sorted((v,T[(i+1)%3]))));E.add(tuple(sorted((v,ne[i]))))
 H=G(n+2,E)
 return H,E
for twisted in (False,True):
 # Search shortest open-port repeated donor patch, breaking on first total.
 for s in range(2,81):
  V=[(p,s-p)for p in range(1,s)if core_ok(p,s-p,twisted)]
  if V:break
 else:raise RuntimeError('no witness')
 p,q=V[0];H,E=original(p,q,twisted)
 Z=Counter()
 for (l,_),n in C(H).items():Z[l]+=n
 assert not set(Z)&BAD
 assert all(2<=len(v)<=3 for v in H.values())
 print('Mobius' if twisted else 'annular','core connectors',p,q,'vertices',len(H),'edges',len(E),'open ports',sum(len(x)==2 for x in H.values()),'literal cycles',sum(Z.values()),'lengths',sorted(Z))
