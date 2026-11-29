"""Exact finite-state compression for two prescribed-group 5-poles."""
from itertools import product
from collections import Counter
N=4
PERM={1:(0,1,2,3),2:(0,2,1,3),3:(0,3,2,1)}
def bits(m):return [x for x in range(4)if m>>x&1]
def shift(m,p):return sum(1<<PERM[p][v]for v in bits(m))
def xor(s,t):
 x=0
 for a,b in product(bits(s),bits(t)):x|=1<<(a^b)
 return x
def R(a,b):return xor(shift(a,2),shift(b,3))|xor(shift(a,3),shift(b,2))
def split(A,B):
 a,c=A;b,d=B
 # a/c and b/d are branch terminal-cut costs with fixed stem parent side 0,
 # with respective group order assignments 01 and 10.
 return min(N,a+b,1+c+d),min(N,c+d,1+a+b)
B={(2,0,1):('A',),(1,1,0):('B',)}
while True:
 old=len(B)
 for X,Y in product(list(B),repeat=2):
  z=(R(X[0],Y[0]),*split(X[1:],Y[1:]))
  if z not in B:B[z]=(X,Y)
 if len(B)==old:break
print('branch types',len(B),sorted(B))
# station = one added branch along macroedge; both external path endpoints
# connect to the same station via unit-capacity graph edges.
def station(br):
 r,c0,c1=br
 col=tuple(shift(r,p^q)if p!=q else 0 for p,q in product(range(1,4),repeat=2))
 # fixed mark A=1 and B=0 gives branch cost c1 when station side0,
 # and c0 when station side1 by complement symmetry.
 cut=tuple(min(c1+p+q,c0+2-p-q,N)for p,q in product(range(2),repeat=2))
 return col,(1,*cut)
def join(X,Y):
 A,C=X;B,D=Y
 # Glue through the shared physical edge. Station end costs include the
 # edge to their intermediate endpoint; the two series copies yield unit
 # mincut capacity and unchanged color. Counting macro-edge attachments
 # for the equal-mark case uses the saturated side mode.
 col=list()
 for p,r in product(range(3),repeat=2):
  z=0
  for q in range(3):z|=xor(A[3*p+q],B[3*q+r])
  col.append(z)
 cut=tuple(min(C[1+2*p]+D[1+q],C[2+2*p]+D[3+q],N)for p,q in product(range(2),repeat=2))
 return tuple(col),(min(2,C[0]+D[0]),*cut)
identity=(tuple(1 if p==q else 0 for p,q in product(range(3),repeat=2)),(0,0,1,1,0))
W={identity:None};todo=[identity]; Z=set(map(station,B))
for w in todo:
 for z in Z:
  x=join(w,z)
  if x not in W:W[x]=(w,z);todo.append(x)
print('directed macroedge states',len(W),'distinct color relations',len({d for d,m in W}))
F=Counter()
for a,c in W:F[tuple(a)]+=1
print('class counts',Counter(F.values()),'restrictive states',sum(a!=(15,)*9 for a,c in W))
pareto=[]
for r,c in W:
 if not any((r,c)!=(s,d) and all(not y&~x for x,y in zip(r,s)) and all(y>=x for x,y in zip(c,d))for s,d in W):
  pareto.append((r,c))
print('pareto modes',len(pareto))
if __name__=='__main__':
 with open('two_modes.txt','w')as f:
  for i,(r,c) in enumerate(pareto):print(i,*r,*c,file=f)
