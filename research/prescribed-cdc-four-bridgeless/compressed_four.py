from collections import defaultdict
from itertools import permutations
import sys
T=defaultdict(list)
for row in open(sys.argv[1]):
 p,q=row.split();T[int(p,16)].append(tuple(map(int,q)))
perm=[]
for q in permutations(range(4)):
 mp=[]
 for x in range(64):
  f=[x&3,x>>2&3,x>>4&3];f.append(f[0]^f[1]^f[2]^1)
  g=[0]*4
  for i,j in enumerate(q):g[j]=f[i]
  mp.append(1<<(g[0]+4*g[1]+16*g[2]))
 sm=[sum((x>>i&1)<<j for i,j in enumerate(q))for x in range(16)]
 inv=[sm.index(x)for x in range(16)]
 perm.append((mp,inv))
def opts(R,C):
 O=set()
 for f,m in perm:
  r=R;p=0
  while r:
   s=r&-r;r-=s;p|=f[s.bit_length()-1]
  O.add((p,tuple(C[j]for j in m)))
 return list(O)
A={}
for P,cuts in T.items():
 a=[0]*16
 for f,m in perm:
  r=P;q=0
  while r:
   s=r&-r;r-=s;q|=f[s.bit_length()-1]
  if P!=q:continue
  for C in cuts:
   for i,j in enumerate(m):a[i]=max(a[i],C[j])
 A[P]=tuple(a)
print('coordinatewise full-stabilizer cut max attained canonically',sum(v in T[p]for p,v in A.items()),'of',len(A))
with open(sys.argv[2],'w')as f:
 for p,C in A.items():print(hex(p)[2:],''.join(map(str,C)),file=f)
X=list(A.items());Y=[opts(*z)for z in X]
cnt=0
for i,(r,a)in enumerate(X):
 for l in Y[:i+1]:
  for s,b in l:
   if r&s:continue
   cnt+=1
   if all(a[z]+b[z]>=4 for z in range(1,15)):
    print('false positive in coarse cut maxima',hex(r),hex(s),a,b)
    quit()
print('coordinatewise-max compression suffices on',cnt,'disjoint normalized orientations')
