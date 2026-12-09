from itertools import product
T=0
for n in range(7):
 cells=[(v,s) for v in range(n+1) for s in range(3)]
 def ports(v,s):
  if s==1:return 'tap',v
  if s==0:return ('input',0) if v==0 else ('wireRight',v-1)
  return ('output',0) if v==n else ('wireLeft',v)
 E=list(dict.fromkeys(p for v,s in cells if (p:=ports(v,s))[0] not in ('wireRight','wireLeft')))
 assert len(set(map(lambda c:ports(*c),cells)))==3*(n+1)
 assert len(E)+n+(n+1)==3*n+4
 for a in product((0,1),repeat=len(E)):
  U=dict(zip(E,a)); winners=[]
  for b in product((0,1),repeat=n):
   def at(v,s):
    p,i=ports(v,s)
    return b[i] if p in ('wireRight','wireLeft') else U[p,i]
   if all(at(v,0)==at(v,1)==at(v,2) for v in range(n+1)):winners.append(b)
   T+=1
  assert winners==([(U['input',0],)*n] if len(set(a))==1 else [])
print(T,'external/internal Boolean assignments checked against the actual slot layout')
