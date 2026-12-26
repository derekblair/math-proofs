from fractions import Fraction as F
from itertools import product,permutations
from collections import defaultdict
from math import prod
import random
R=random.Random(848228)
def W(*shape):
 x,y,z=sorted(map(F,shape),reverse=True)
 return x+y if z*(x+y)<=x*y else (x*y+x*z+y*z)**2/(4*x*y*z)
β=F('1.440184')
T=dict([
 ('main-MM',W(1,'.998','.51')),('length4-query',F('1.49')+3*F('.002')),
 ('high-row-precomputation',F('1.998')),('theta general',F('1.991')),
 ('theta223-dense',W('1.05','.63','.63')),('theta223',F('1.79')),
 ('adjacent repeated',F('1.006')+F('1.25')*F('.793')),
 ('adjacent anchored theta223',1-F('.793')+F('1.79')),
 ('adjacent C5',F('1.004')+F('.972')),('one-direct both high',W(1,'.79','.75')),
 ('one-direct right only high',W('1.174','.754','.422')),
 ('one-direct both low',W('1.006','.922','.008')),('universal A plain',F('.51')+β),
 ('universal B',F('.32')+F(5,3)),('universal rim',F('.40')+F(27,17)),
 ('high spoke A',F('.555')+β),('high spoke d',F('.614')+F(18,13)),
 ('spoke all high',W('1.219','.774','.447')),
 ])
assert max(T.values())==T['high spoke d']<F('1.999')
for k,x in sorted(T.items()):print(k,x,f'{float(x):.12f}')
assert 22*2*120//2==2640 and 2640==20*132

def gen(n):return [[R.choice((-2,-1,0,0,1,2)) for _ in range(n)] for i in range(n)]
def full(n,E,k):return sum(prod(w[x[a]][x[b]] for a,b,w in E) for x in product(range(n),repeat=k))
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def tr(X):return list(map(list,zip(*X)))

def adjacency(n):
 V=range(n)
 AB,AC,AD,BC,DX,CX,DY,CY,DZ,BZ=[gen(n) for i in range(10)]
 E=[(0,1,AB),(0,2,AC),(0,3,AD),(1,2,BC),(3,4,DX),(2,4,CX),(3,5,DY),(2,5,CY),(3,6,DZ),(1,6,BZ)]
 ref=full(n,E,7)
 # Low apex enumeration versus literal mediator cube contraction.
 U,VV,S=mm(DX,tr(CX)),mm(DY,tr(CY)),mm(DZ,tr(BZ))
 ans=sum(AB[a][b]*AC[a][c]*AD[a][d]*BC[b][c]*U[d][c]*VV[d][c]*S[d][b]
       for a,b,c,d in product(V,repeat=4))
 assert ans==ref
 dense=0;theta=0
 for a in V:
  # Q_a is constructed independently by fixed mediator coordinates.
  Q={(x,y,z):sum(AD[a][d]*DX[d][x]*DY[d][y]*DZ[d][z] for d in V) for x,y,z in product(V,repeat=3)}
  Z=mm([[BC[b][c]*AB[a][b] for b in V] for c in V],BZ)
  dense+=sum(w*AC[a][c]*CX[c][x]*CY[c][y]*Z[c][z] for (x,y,z),w in Q.items() for c in V)
  # Generic theta223 represented as triangle after matching two mediator labels.
  for x,y in product(V,repeat=2):
   Arows=[sum(AC[a][c]*CX[c][x]*CY[c][y]*BC[b][c]*AB[a][b] for c in V) for b in V]
   Drows=[sum(AD[a][d]*DX[d][x]*DY[d][y]*DZ[d][z] for d in V) for z in V]
   theta+=sum(Arows[b]*Drows[z]*BZ[b][z] for b,z in product(V,repeat=2))
 assert dense==theta==ref

def three(n):
 V=range(n);AB,AX,ZX,AY,YW,ZW,BU,ZU,BV,ZV=[gen(n) for i in range(10)]
 E=[(0,1,AB),(0,3,AX),(2,3,ZX),(0,4,AY),(4,5,YW),(2,5,ZW),
  (1,6,BU),(2,6,ZU),(1,7,BV),(2,7,ZV)]
 ref=full(n,E,8)
 # All-low table keyed by the three equality coordinates x,u,v.
 L,Ri=defaultdict(int),defaultdict(int)
 for a,b,x,y,u,v in product(V,repeat=6):
  L[(x,u,v),y]+=AB[a][b]*AX[a][x]*AY[a][y]*BU[b][u]*BV[b][v]
 for z,x,w,u,v in product(V,repeat=5):
  Ri[(x,u,v),w]+=ZX[z][x]*ZW[z][w]*ZU[z][u]*ZV[z][v]
 low=sum(L[k,y]*Ri[k,w]*YW[y][w] for k in product(V,repeat=3) for y,w in product(V,repeat=2))
 # B-high global equality key now uses fixed B image and shared x.
 Q0,Q1=mm(BU,tr(ZU)),mm(BV,tr(ZV))
 L,Ri=defaultdict(int),defaultdict(int)
 for b,a,x,y in product(V,repeat=4):L[(b,x),y]+=AB[a][b]*AX[a][x]*AY[a][y]
 for b,z,x,w in product(V,repeat=4):Ri[(b,x),w]+=Q0[b][z]*Q1[b][z]*ZX[z][x]*ZW[z][w]
 highB=sum(L[k,y]*Ri[k,w]*YW[y][w] for k in product(V,repeat=2) for y,w in product(V,repeat=2))
 # A-high uses the old closed two-mediator hinge factor.
 R0,R1=mm(AX,tr(ZX)),mm(mm(AY,YW),tr(ZW))
 highA=0
 for a in V:
  J={(u,v):sum(R0[a][z]*R1[a][z]*ZU[z][u]*ZV[z][v] for z in V) for u,v in product(V,repeat=2)}
  highA+=sum(AB[a][b]*BU[b][u]*BV[b][v]*J[u,v] for b,u,v in product(V,repeat=3))
 assert low==highB==highA==ref

def spoke(n):
 V=range(n);AB,AC,AE,AZ,CD,ED,ZD,BC,BE=[gen(n) for i in range(9)]
 E=[(0,1,AB),(0,2,AC),(0,3,AE),(0,5,AZ),(2,4,CD),(3,4,ED),(5,4,ZD),(1,2,BC),(1,3,BE)]
 ref=full(n,E,6)
 K=list(product(V,repeat=2))
 X={(a,c,e):AC[a][c]*AE[a][e]*sum(AB[a][b]*BC[b][c]*BE[b][e] for b in V) for a in V for c,e in K}
 Y={(z,c,e):sum(CD[c][d]*ED[e][d]*ZD[z][d] for d in V) for z in V for c,e in K}
 assert sum(AZ[a][z]*X[a,c,e]*Y[z,c,e] for a,z in product(V,repeat=2) for c,e in K)==ref
A=B=C=0
for i in range(100):
 n=2+i%2
 adjacency(n);three(n);spoke(n)
print('100 each signed literal controls for adjacent doubly-subdivided, one-direct length3, spoke-subdivided wheel')
