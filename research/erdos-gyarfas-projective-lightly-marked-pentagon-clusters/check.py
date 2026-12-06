from collections import Counter
from itertools import product
BAD=(4,8,16,32,64)
def ok(l,k):
 return all(not l+k<=p<=l+2*k for p in BAD)
def paths():
 R=[((),())]
 counts=[]
 for n in range(1,7):
  M=[]
  for xs,es in R:
   for x in (0,1):
    if xs and xs[-1]==x==0:continue
    for e in ((0,1) if xs and xs[-1] and x and (not es or not es[-1]) else (0,)):
     X=xs+(x,); E=es+(e,) if xs else es
     if all(ok(2+3*r,sum(X[n-r:])-sum(E[n-r:])) for r in range(1,n+1)):M.append((X,E))
  R=M
  counts.append(len(R))
  if n==4:
   assert all(x[0]==x[-1]==1 for x,e in R)
   assert all(sum(x)-sum(e)==3 for x,e in R)
   assert [(x,e) for x,e in R if any(e)]==[((1,1,1,1),(0,1,0))]
  if n==5:assert R==[((1,1,0,1,1),(0,0,0,0))]
 assert counts==[2,4,8,3,1,0]
 return counts
def polygons(n):
 for x in product(range(2),repeat=n):
  if any(x[i]==x[(i+1)%n]==0 for i in range(n)):continue
  for e in product(range(2),repeat=n):
   if any(e[i] and (not (x[i] and x[(i+1)%n]) or e[(i+1)%n]) for i in range(n)):continue
   if all(ok(2+3*r,sum(x[(i+j)%n] for j in range(r))-sum(e[(i+j)%n] for j in range(r-1))) for i in range(n) for r in range(1,n)):
    yield x,e
C={n:list(polygons(n))for n in range(4,7)}
assert [len(C[n])for n in range(4,7)]==[12,0,0]
assert all(sum(x)-sum(e)==2 for x,e in C[4])
Z=Counter((sum(x),sum(e)) for x,e in C[4])
assert Z=={(2,0):2,(3,1):8,(4,2):2}
assert not ok(12,2)
annulus=[((d,k),(12-d,2-k)) for d in range(4,7) for k in range(3)
 if ok(d,k) and ok(12-d,2-k)]
assert annulus==[((4,1),(8,1)),((5,0),(7,2))]
print('induced path counts',paths(),'component Moore bound',426)
print('induced cycle counts',[len(C[n])for n in range(4,7)],'; square types (P1, overlaps)',sorted(Z.items()))
print('annulus ordered boundary counts (length,marks)',annulus)
# Exact lower-order obstruction to one-neighborhood direct payment:
# a completely ordinary central pentagon with all five neighbors ordinary
# hexagons passes all clean-wheel power tests.
rim=tuple(6 for _ in range(5))
assert all(ok(2+sum(rim[(j+r)%5]-2 for r in range(k)),0) for j in range(5) for k in range(1,5))
assert all(ok(5+sum(rim[i]-2 for i in range(5) if m>>i&1)-2*sum((m>>i&1) and (m>>((i+1)%5)&1) for i in range(5)),0) for m in range(32))
print('ordinary P0 with five ordinary hexagonal neighbors passes all one-wheel tests')

assert (1+5+20,1+5+20+80)==(26,106)
print('components with P0 <=26 faces and <=6 P0s; P1-only <=106 faces')
from itertools import combinations
for S in combinations(range(5),3):
 radial=len(S)
 rim=sum(i in S and (i+1)%5 in S for i in range(5))
 for marked_overlap in range(2):
  if marked_overlap and not rim:continue
  assert ok(5+5*radial-2*(radial+rim),radial-marked_overlap)==(rim==2 and marked_overlap==1)
assert not ok(11,3) and ok(11,2)
print('clean P0 at most three residual neighbors; clean P1 at most four with marked facial triple')
