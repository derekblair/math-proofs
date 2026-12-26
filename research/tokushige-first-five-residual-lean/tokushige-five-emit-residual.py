from math import comb
import sys
def comps(n):return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]
def ws(z):return comb(sum(z),z[0])*comb(z[1]+z[2],z[1])
def row(k,m):
 q=[0]*5
 for a in comps(m[0]):
  for b in comps(m[1]):
   c=tuple(x-y-z for x,y,z in zip((k+1,k,k),a,b))
   if min(c)<0:continue
   z=(a[0]+b[1]+c[2],a[1]+b[2]+c[0],a[2]+b[0]+c[1])
   w=ws(a)*ws(b)*ws(c)
   q[0]+=w
   for i in (2,3,4,5):
    if any(x<k+1-i or k+i<x for x in z):q[i-1]+=w
 return sum(x << (i*30) for i,x in enumerate(q))
k=int(sys.argv[1])
print('set_option maxHeartbeats 0')
print('namespace TokushigeFiveResidual')
ms=comps(3*k+1)
vs=[row(k,m) for m in ms]
ms_s=[str(m).replace(' ','') for m in ms]
for i,(m,w) in enumerate(zip(ms_s,vs)):
 print(f'theorem row{k}_{i} : rowPacked {k} {m} = {w} := by decide')
print(f'theorem mapped{k} : (comps {3*k+1}).map (rowPacked {k}) = ['+', '.join(map(str,vs))+'] := by')
print('  change ['+', '.join(f'rowPacked {k} '+m for m in ms_s)+'] = _')
print('  rw ['+','.join(f'row{k}_{i}' for i in range(len(ms)))+']')
print(f'theorem checked{k} : checked {k} = true := by')
print('  unfold checked')
print(f'  rw [show 3 * {k} + 1 = {3*k+1} by decide,mapped{k}]')
print('  decide')
print(f'#print axioms checked{k}')

print('end TokushigeFiveResidual')
