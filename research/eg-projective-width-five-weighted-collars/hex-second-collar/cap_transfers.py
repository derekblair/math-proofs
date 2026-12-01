from itertools import combinations
H=[set() for _ in range(15)]
def add(a,b):H[a].add(b);H[b].add(a)
for i in range(5):
 add(i,(i+2)%5);add(i,5+i);add(5+i,10+i);add(10+i,5+(i+1)%5)
def simple_masks(a,b,forbidden):
 masks=set()
 def visit(v,m):
  if v==b:masks.add(m);return
  for w in H[v]-forbidden:
   if not (m>>w)&1:visit(w,m|(1<<w))
 visit(a,1<<a)
 return masks
d={k:{m.bit_count()-1 for m in simple_masks(10,10+k,set())} for k in (1,2)}
assert d=={1:{2}|set(range(5,14)),2:set(range(4,15))}
def pow2(x):return x>=4 and x&(x-1)==0
def forbidden(t,shifts):return any(pow2(t+s) for s in shifts)
assert all(forbidden(t,d[2]) for t in range(18,29))
assert forbidden(14,d[1])
assert all(64-t in d[1] for t in range(54,59))
ports={10,11,12,13}
R={(a,b):simple_masks(a,b,ports-{a,b}) for a,b in combinations(sorted(ports),2)}
ext={}
for j in (11,12,13):
 a=(10,j); b=tuple(sorted(ports-set(a)))
 ext[j]={u.bit_count()+v.bit_count()-2 for u in R[a] for v in R[b] if not u&v}
shifts=ext[12]|ext[13]
assert shifts==set(range(6,13))
assert all(forbidden(t,shifts) for t in range(24,27))
print('Hex cap two-port offsets',[(k,sorted(v)) for k,v in d.items()])
print('Four-port offsets for interior adjacent pair matching 01|23',sorted(shifts))
print('Consecutive-pair gap 18..28, no single t=14, four-face chain 54..58 all checked')
