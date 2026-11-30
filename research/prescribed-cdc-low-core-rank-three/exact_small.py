from functools import cache
from itertools import combinations
@cache
def shapes(n):
 if n==1:return ('x',)
 return tuple((a,b) for l in range(1,n//2+1) for i,a in enumerate(shapes(l)) for j,b in enumerate(shapes(n-l)) if l!=n-l or i<=j)
def structure(t):
 paths=[];masks=[]
 def rec(t,bits):
  k=len(masks);masks.append(0);bits|=1<<k
  if t=='x':
   mask=1<<len(paths);paths.append(bits)
  else:mask=rec(t[0],bits)|rec(t[1],bits)
  masks[k]=mask;return mask
 rec(t,0)
 ps=[(a,b,(paths[a]^paths[b]) | 1<<((paths[a]&paths[b]).bit_length()-1)) for a,b in combinations(range(len(paths)),2)]
 mats=[((a,b),(c,d),(e,f)) for i,(a,b,m) in enumerate(ps) for j in range(i+1,len(ps)) for c,d,h in (ps[j],) if not m&h for e,f,k in ps[j+1:] if not (m|h)&k]
 return set(masks),mats
def patterns(n):
 def doubles(left,k,floor):
  if not k:yield (),left;return
  for a,b in combinations(left,2):
   if a<=floor:continue
   for tail,rest in doubles(tuple(x for x in left if x not in (a,b)),k-1,a):
    yield ((a,b),)+tail,rest
 for seq,rest in doubles(tuple(range(n)),n-6,-1):
  z=[-1]*n
  for i,g in enumerate(seq+tuple((j,) for j in rest)):
   for j in g:z[j]=i
  yield tuple(z),tuple((1<<a)|(1<<b) for a,b in seq)
def has_rank3(t,mat):
 for ab,cd,ef in mat:
  x,y,z=((1<<t[a])^(1<<t[b]) for a,b in (ab,cd,ef))
  if x and y and z and x!=y and y!=z and x!=z and x^y^z: return True
 return False
from geometry import witnesses
def color_mats(t):
 vals=iter(range(len(tleaves(t))))
 def marks(t):return next(vals) if t=='x' else (marks(t[0]),marks(t[1]))
 return {tuple(sorted(z)) for z in witnesses(marks(t)) if len(z)>=3}
def tleaves(t):return ('x',) if t=='x' else tleaves(t[0])+tleaves(t[1])
def has(t,mat):
 for pairs in mat:
  dirs={(1<<t[a])^(1<<t[b]) for a,b in pairs}-{0}
  if len(dirs)>=4:return True
  if len(dirs)==3:
   a,b,c=dirs
   if a^b^c:return True
 return False
for n in (8,9):
 k=fail=0
 for shape in shapes(n):
  regions,_=structure(shape)
  mats=color_mats(shape)
  for p,dups in patterns(n):
   if sum(m not in regions for m in dups)<2:continue
   k+=1
   if not has(p,mats):
    fail+=1
    if fail<=10:print('FAIL',n,shape,p,dups,flush=True)
 print('END',n,len(shapes(n)),k,fail,flush=True);assert not fail
