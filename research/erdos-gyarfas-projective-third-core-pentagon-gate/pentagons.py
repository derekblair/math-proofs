from explore import *
P=[t for t in combinations_with_replacement(range(6),5) if ok(t)]
assert P==[tuple(map(int,s)) for s in ('00000','00001','00013','00112','00113','01111','03333','11111','12333','13333')]
print('pentagon tags',[(i,''.join(map(str,t)),bounds(t)) for i,t in enumerate(P)])
H=[]
for i,F in enumerate(P):
 for j,G in enumerate(P[i:],i):
  for a in combinations_with_replacement(sorted(set(F)),2):
   L=diff(F,a)
   if L is None:continue
   for b in product(sorted(set(G)),repeat=2):
    M=diff(G,b)
    if M is None:continue
    q=tuple(third(x,y) for x,y in zip(a,b))
    if None in q or not ok(L+M+q):continue
    if (i,j) not in H:H.append((i,j))
assert H==[(0,1),(1,1),(2,4),(3,4),(4,4)],H
print('possible adjacent pentagon tags',H)
