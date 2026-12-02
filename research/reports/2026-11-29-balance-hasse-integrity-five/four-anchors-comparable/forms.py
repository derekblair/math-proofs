from itertools import permutations,combinations,product
from math import prod
P=tuple(permutations(range(4)))
pairs=tuple(combinations(range(4),2))
forms=set()
for ori in product((0,1,2),repeat=len(pairs)):
 A={(a,b) if d==1 else (b,a) for (a,b),d in zip(pairs,ori) if d}
 if any((x,z) not in A for x,y in A for t,z in A if t==y):continue
 forms.add(min(tuple(sorted((p[x],p[y]) for x,y in A)) for p in P))

def info(A):
 S=[(L,U) for L in range(16) for U in range(16) if not L&U
    and all((not L>>y&1 or L>>x&1) and (not U>>x&1 or U>>y&1) for x,y in A)
    and all((x,y) in A for x in range(4) if L>>x&1 for y in range(4) if U>>y&1)]
 G=[prod(sum(all((not L>>a&1 or O.index(a)<g) and (not U>>a&1 or g<=O.index(a))
                 for a in range(4)) for g in range(5)) for L,U in S)
    for O in P if all(O.index(x)<O.index(y) for x,y in A)]
 return len(S),len(G),max(G)

def sig(A):
 return [(L,U) for L in range(16) for U in range(16) if not L&U and (L or U)
    and all((not L>>y&1 or L>>x&1) and (not U>>x&1 or U>>y&1) for x,y in A)
    and all((x,y) in A for x in range(4) if L>>x&1 for y in range(4) if U>>y&1)]
C=[A for A in sorted(forms,key=lambda x:(-info(x)[0],len(x),x)) if A]
if __name__=='__main__':
 print(len(C))
 for A in C:
  S=sig(A); O=[p for p in P if all(p.index(a)<p.index(b) for a,b in A)]
  print(len(S),len(O),len(A))
  for o in O:
   print(*o)
   for l,u in S:print(max((o.index(i) for i in range(4) if l>>i&1),default=-1),min((o.index(i) for i in range(4) if u>>i&1),default=4))
