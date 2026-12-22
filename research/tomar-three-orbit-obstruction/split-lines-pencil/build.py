from signature import *
P=list(product(range(3),repeat=3))
coords={p:i for i,p in enumerate(P)}
def triple(a,b):
 return tuple(sorted((a,b,coords[tuple((-x-y)%3 for x,y in zip(P[a],P[b]))])))
T=sorted({triple(p,q)for p,q in combinations(range(27),2)})
V=[[]for _ in range(8)]
for i,t in enumerate(T):
 x,y,z=map(P.__getitem__,t)
 m=sum(1<<j for j in range(3)if x[j]==y[j]==z[j])
 V[m].append(i)
F=Fixed(T,[])
Q=[(m,F.classes(S))for m,S in enumerate(V)if S]
X=[(m,list(F.split(V[m],C)))for m,C in Q]
print('regions',[(m,len(V[m]),len(C),len(dict(X)[m]))for m,C in Q])
print('bases',__import__('math').prod(len(c)for m,c in X))
sig=[m for i in range(117) for m in (next(j for j,S in enumerate(V)if i in S),)]
C=F.classes(range(117))
for f in range(3):
 z=1<<f
 demand=Counter({m:len(V[m])//9 for m in range(8)if not m&z and V[m]})
 Y=[c for c in C if Counter(sig[b]for b in c)==demand]
 print(f,'relaxed count',len(Y),'demand',demand)
