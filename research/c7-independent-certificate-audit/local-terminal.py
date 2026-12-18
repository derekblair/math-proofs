import json,itertools as it,math
from collections import Counter
A=json.load(open('tang-profile.json')); U=A['U']; K=A['rules']['K4a']; labels='BNADOHV'
rel={'B':'OHV','N':'ADOHV','A':'NDH','D':'NAV','O':'BN','H':'BNA','V':'BND'}
def good(a,b):return any(y in rel[x] for x,y in zip(a,b))
P=list(it.product(labels,repeat=4)); W=[math.prod(U[labels.index(x)] for x in q) for q in P]
def cost(K):
 H=[P.index(tuple(x)) for x in K]
 return sum(W[i] for i in H)
def better(K):
 H=[P.index(tuple(x)) for x in K]; C=sum(W[i] for i in H)
 # all candidates with exact loss encoded by an integer mask on the current set
 D=[]
 for i,p in enumerate(P):
  if i in H:continue
  m=sum(1<<k for k,j in enumerate(H) if not good(p,P[j]))
  D.append((W[i],i,m))
 def loss(m):return sum(W[H[k]] for k in range(len(H)) if m>>k&1)
 dcache={m:loss(m) for a,b,m in D}
 best=max(((w-dcache[m],i,m,None) for w,i,m in D),default=(0,0,0,None))
 for pos,(w,i,m) in enumerate(D):
  for z,j,n in D[pos+1:]:
   if not good(P[i],P[j]):continue
   if w+z<=max(dcache[m],dcache[n])+best[0]:continue
   u=m|n
   if u not in dcache:dcache[u]=loss(u)
   q=w+z-dcache[u]
   if q>best[0]:best=(q,i,u,j)
 q,i,m,j=best
 if q<=0:return K,False
 G=[P[h] for k,h in enumerate(H) if not(m>>k&1)]+[P[i]]+([] if j is None else [P[j]])
 return G,True
M=cost(K)
K1,changed=better(K)
assert not changed and M==int(json.load(open('tang.json'))['M'])
print('PASS exact 1/2-add exchanges around terminal K4a')
