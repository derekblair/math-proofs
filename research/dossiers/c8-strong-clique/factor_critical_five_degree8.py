from itertools import combinations,permutations
E=list(combinations(range(5),2)); pos={e:i for i,e in enumerate(E)}
P=[tuple(pos[tuple(sorted((p[x],p[y])))] for x,y in E) for p in permutations(range(5))]
seen=set()
for m in range(1<<10):
 if m in seen:continue
 bits=[i for i in range(10) if m>>i&1]
 seen.update(sum(1<<p[i] for i in bits) for p in P)
 A=[0]*5
 for i in bits:
  x,y=E[i];A[x]|=1<<y;A[y]|=1<<x
 C=1
 for _ in range(5):
  for x in range(5):
   if C>>x&1:C|=A[x]
 if C!=31:continue
 def pm(q):
  if q==0:return True
  x=(q&-q).bit_length()-1;q^=1<<x
  return any(pm(q^(1<<y)) for y in range(5) if (q&A[x])>>y&1)
 if all(pm(31^(1<<x)) for x in range(5)):
  print('FC',len(bits),*A)
