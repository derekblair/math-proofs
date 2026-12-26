from fractions import Fraction as F
from itertools import product
from collections import defaultdict, Counter
import ast, random

def W(x,y,z):
 x,y,z=sorted(map(F,(x,y,z)),reverse=True)
 return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)
B=F('1.440184')
claims={
'weighted C4 bound':B,'theta high row':F('1.96'),
'theta direct mask':F(7,4),'theta low arm mask':F('1.12')*F(5,3),
'theta one light':F('1.74'),'theta one heavy':F('1.74'),
'theta two light':F('1.92'),'theta two heavy':F('.32')+F('1.12')*B,
'K4 cores low':F('1.96'),'mask rows':F('1.955'),'mask lookup':F('1.57'),
'K4 cores grouped':W(1,'.955','.52'),'K4 core low lift':F('1.045')*F(5,3),
'K4 adjacent tiny anchor':max(F('.52')+B,F('1.09')*B),
'wheel':max(F('.51')+B,F(1)+F('1.25')*F('.49')),
'one-direct both low':F('1.96'),'one-direct only one end high':F('1.80'),
'one-direct both high':W(1,'.76','.76'),
}
assert max(claims.values()) == F('1.960184') < F('1.961')
assert (13-6*B)**2 < 19 and (13-6*B)>0
for key,v in sorted(claims.items()):print(f'{key}: {v} = {float(v):.10f}')
theta=[];hist=Counter()
for line in open('BLOCKS.log'):
 if not line.startswith('('):continue
 h,raw=line.rsplit(') ',1);n,s=ast.literal_eval(h+')')
 if n=='cycle':continue
 D={j[:2] for j in s if j[2]==1}
 S=[(a,b,L) for a,b,L,q in s for _ in range(q)]
 def extras(pair):return sorted(L for a,b,L in S if (a,b)==pair and L>1)
 if n==2:
  theta.append(sorted(L for _,_,L in S));hist['theta raw']+=1
 if n==3:
  M=set((a,b) for a in range(n) for b in range(a+1,n))-D
  if len(D)==2:
   L=[2]+extras(next(iter(M)))
   assert len(L)>=2
   if len(L)>=3:theta.append(L)
   hist['triangle -> two-direct']+=1
  if len(D)==1:
   assert sorted(extras(p) for p in M)==[[2,2],[2,2]]
   hist['triangle -> one-direct']+=1
 if n==4:
  M=set((a,b) for a in range(n) for b in range(a+1,n))-D
  if len(D)==5:
   assert extras(next(iter(M))) in ([2],[3],[2,2])
   hist['five-direct']+=1
  if len(D)==4:
   if len(set(sum((list(p) for p in M),[])))==4:
    assert sorted(extras(p) for p in M) in ([[],[]],[[2],[2]])
    hist['four-direct disjoint']+=1
   else:
    assert sorted(extras(p) for p in M)==[[2],[2]]
    hist['four-direct adjacent']+=1
for L in theta:
 if 1 in L:assert max(L)<=6;continue
 assert min(L)==2 and len(L)>=3 and max(L)<=4
 assert sum(x>=3 for x in L)<=2
 if sum(x>=3 for x in L)==2:assert sorted(x for x in L if x>=3)==[3,3]
 assert sum(L)<=10
print('Exact support obligations:',dict(hist),'nontrivial original/folded theta menu entries',len(theta))

# Independent literal integer factors. Distinct roles may take the same label.
R=random.Random(486371); N=3; V=range(N)
def fac():return [[R.choice([-2,-1,0,0,1,2]) for j in V] for i in V]
def lit(edges,h,domain=None):
 if domain is None:domain=[V]*h
 s=0
 for a in product(*domain):
  z=1
  for i,j,e in edges:z*=e[a[i]][a[j]]
  s+=z
 return s
def path(A):
 out=A[0]
 for B in A[1:]:out=[[sum(out[i][k]*B[k][j] for k in V) for j in V] for i in V]
 return out
def transpose(A):return list(map(list,zip(*A)))
def mult(*a):
 p=1
 for v in a:p*=v
 return p

def test_theta(L,fixed_high,n=3):
 # 0,1 are hubs. Simulate arbitrary split location, not numerical degrees
 # on artificially tiny graphs; all route conditions are tested separately.
 paths=[[fac() for _ in range(l)] for l in L]
 E=[]; first=2
 for P in paths:
  keys=[0]+list(range(first,first+len(P)-1))+[1];first+=len(P)-1
  E+=list(zip(keys,keys[1:],P))
 ref=lit(E,first)
 if fixed_high is None: # direct mask or all-low arm
  Q=[path(P) for P in paths]
  gate=Q[0]
  ans=sum(mult(*(q[u][v] for q in Q)) for u,v in product(V,repeat=2) if gate[u][v])
  return ans==ref
 T=[defaultdict(int),defaultdict(int)]
 for side in range(2):
  P=[]
  for i,H in enumerate(fixed_high):
   if side==0:P.append(path(paths[i][:H[0]]))
   else:P.append(transpose(path(paths[i][H[-1]:])))
  for h in V:
   for k in product(V,repeat=len(P)):
    T[side][k]+=mult(*(q[h][x] for q,x in zip(P,k)))
 fixed=[i for i,H in enumerate(fixed_high) if len(H)==1]
 rest=[i for i,H in enumerate(fixed_high) if len(H)>1]
 Q=[path(paths[i][fixed_high[i][0]:fixed_high[i][-1]]) for i in rest]
 G=[defaultdict(lambda:defaultdict(int)) for _ in range(2)]
 for side in range(2):
  for k,c in T[side].items():G[side][tuple(k[i] for i in fixed)][tuple(k[i] for i in rest)]+=c
 ans=0
 for k in G[0].keys()&G[1].keys():
  X,Y=G[0][k],G[1][k]
  brute=sum(x*y*mult(*(q[j][l] for q,j,l in zip(Q,p,r))) for p,x in X.items() for r,y in Y.items())
  if len(rest)==2:
   A=[[X[i,j] for j in V] for i in V]
   B=[[Y[i,j] for j in V] for i in V]
   verify=lit([(0,1,A),(0,2,Q[0]),(1,3,Q[1]),(2,3,B)],4)
  elif len(rest)==1:
   verify=sum(X[i,]*Q[0][i][j]*Y[j,] for i,j in product(V,repeat=2))
  else:verify=X[()]*Y[()]
  assert brute==verify
  ans+=verify
 return ans==ref

def quad(kind):
 # Explicit signed original-edge factors, masked raw term baseline and
 # independent compressed route using a true synthetic tuple domain.
 if kind=='five':
  ab,ac,ad,bc,bd,cx,xd,cy,yd=[fac() for _ in range(9)]
  E=[(0,1,ab),(0,2,ac),(0,3,ad),(1,2,bc),(1,3,bd),(2,4,cx),(4,3,xd),(2,5,cy),(5,3,yd)]
  ref=lit(E,6)
  U={(a,b,c):ac[a][c]*bc[b][c] for a,b,c in product(V,repeat=3) if ab[a][b]}
  Z={(a,b,d):ad[a][d]*bd[b][d] for a,b,d in product(V,repeat=3) if ab[a][b]}
  P,Q=path([cx,xd]),path([cy,yd])
  return ref==sum(ab[a][b]*U[a,b,c]*Z[a,b,d]*P[c][d]*Q[c][d] for a,b,c in U for d in V)
 if kind=='disjoint':
  ab,ac,db,dc,ax,xd,by,yc=[fac() for _ in range(8)]
  E=[(0,1,ab),(0,2,ac),(3,1,db),(3,2,dc),(0,4,ax),(4,3,xd),(1,5,by),(5,2,yc)]
  P,Q=path([ax,xd]),path([by,yc])
  return lit(E,6)==sum(P[a][d]*(ab[a][b]*db[d][b])*(ac[a][c]*dc[d][c])*Q[b][c] for a,b,c,d in product(V,repeat=4))
 ab,ac,ad,bc,bx,xd,dy,yc=[fac() for _ in range(8)]
 E=[(0,1,ab),(0,2,ac),(0,3,ad),(1,2,bc),(1,4,bx),(4,3,xd),(3,5,dy),(5,2,yc)]
 ans=0
 for a in V:
  Q=[[sum(xd[x][d]*ad[a][d]*dy[d][y] for d in V) for y in V] for x in V]
  B=[[ab[a][b]*bc[b][c]*ac[a][c] for c in V] for b in V]
  ans+=lit([(0,1,bx),(1,2,Q),(2,3,yc),(0,3,B)],4)
 return lit(E,6)==ans

def tri(z_high,a_high,b_high):
 Q=[[fac(),fac()] for _ in range(4)];ab=fac()
 ref=lit([(0,1,ab),(0,3,Q[0][0]),(3,2,Q[0][1]),(0,4,Q[1][0]),(4,2,Q[1][1]),
          (1,5,Q[2][0]),(5,2,Q[2][1]),(1,6,Q[3][0]),(6,2,Q[3][1])],7)
 P=[path(A) for A in Q]
 if z_high:
  ans=sum(P[0][a][z]*P[1][a][z]*P[2][b][z]*P[3][b][z]*ab[a][b] for z,a,b in product(V,repeat=3))
 elif a_high and b_high:
  # Dense three-factor matrix/trace view.
  AC=[[P[0][a][z]*P[1][a][z] for z in V] for a in V]
  CB=[[P[2][b][z]*P[3][b][z] for b in V] for z in V]
  M=path([AC,CB])
  ans=sum(ab[a][b]*M[a][b] for a,b in product(V,repeat=2))
 elif a_high or b_high:
  if b_high:P=P[2:]+P[:2];Q=Q[2:]+Q[:2];ab=transpose(ab)
  ans=0
  for a in V:
   Z=[[sum(P[0][a][z]*P[1][a][z]*Q[2][1][x][z]*Q[3][1][y][z] for z in V) for y in V] for x in V]
   ans+=sum(ab[a][b]*Q[2][0][b][x]*Q[3][0][b][y]*Z[x][y] for b,x,y in product(V,repeat=3))
 else:
  ans=0
  for x,y,u,v in product(V,repeat=4):
   Z=sum(Q[0][1][x][z]*Q[1][1][y][z]*Q[2][1][u][z]*Q[3][1][v][z] for z in V)
   E=sum(ab[a][b]*Q[0][0][a][x]*Q[1][0][a][y]*Q[2][0][b][u]*Q[3][0][b][v] for a,b in product(V,repeat=2))
   ans+=Z*E
 return ans==ref
tests=0
for _ in range(36):
 for L,H in [([1,2,6],None),([2,2,3,3],None),([2,2,2],[[1],[1],[1]]),([2,2,4],[[1],[1],[1,3]]),([2,3,3],[[1],[1,2],[1,2]]),([2,2,3,3],[[1],[1],[1,2],[1,2]])]:
  assert test_theta(L,H);tests+=1
 for k in ('five','disjoint','adjacent'):assert quad(k);tests+=1
 for a,b,c in product(range(2),repeat=3):assert tri(a,b,c);tests+=1
print(tests,'independent signed literal grouping controls passed')
