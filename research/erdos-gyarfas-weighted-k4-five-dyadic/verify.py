from itertools import combinations,permutations,product
from functools import reduce
from math import gcd,lcm
from collections import Counter
import sympy as s
ES=list(combinations(range(4),2))
C=[(0,1,2),(0,1,3),(0,2,3),(1,2,3),(0,1,2,3),(0,1,3,2),(0,2,1,3)]
def incidence(c):
 u=[0]*6
 for a,b in zip(c,c[1:]+c[:1]):u[ES.index(tuple(sorted((a,b))))]+=1 if a<b else -1
 return u
Z=[incidence(c)for c in C]
W=[list(map(abs,z))for z in Z]
def lift(g):
 G=[[]for _ in range(12)]
 for j,((a,b),v) in enumerate(zip(ES,(0,0,0)+g)):
  for k in range(3):
   x=3*a+k;y=3*b+(k+v)%3
   G[x].append((y,j));G[y].append((x,j))
 return G
def literal(G):
 S={};V=[0]*6
 def go(a,t,U,L):
  for b,j in G[a]:
   if b==t and len(L)>=3:
    V[j]+=1;S[tuple(V)]=tuple(L);V[j]-=1
   elif b>t and not(U>>b&1):
    V[j]+=1;go(b,t,U|1<<b,L+[b]);V[j]-=1
 for t in range(12):go(t,t,1<<t,[t])
 return S
def nums(B):
 den=lcm(*(int(x.q)for x in B));return tuple(int(x*den)for x in B),den
SIG=[(0,1,2,3,4),(0,1,2,4,5),(0,1,4,5,6)]
def profile(G):
 out={}
 for gaps in product(range(G+1),repeat=4):
  L=[0]
  for h in gaps:L.append(L[-1]+h)
  cl=[0]
  for h in gaps:cl.append(cl[-1]+(h==G))
  for P in permutations(range(5)):
   v=tuple(1<<L[i]for i in P)
   out[v]=tuple(cl[i]for i in P)
 return out
def records(A):
 sy=s.Matrix(A.tolist()+[[1 if i==0 else 0 for i in range(6)]])
 j=0
 while not sy.det():
  j+=1
  sy=s.Matrix(A.tolist()+[[1 if i==j else 0 for i in range(6)]])
 M=sy.inv();F=[(list(r[:5]),r[5])for r in M.tolist()]
 B=[]
 for u,v in F:
  if not v:B.append(nums(u)[0])
 for u,v in F:
  if v>0:
   for x,y in F:
    if y<0:B.append(nums([v*b-y*a for a,b in zip(u,x)])[0])
 return list(set(B))
sigs=[]
m=0
for sig in SIG:
 A=s.Matrix([W[i]for i in sig]);I=records(A);m=max(m,max(sum(map(abs,i))for i in I))
 CS=[]
 for g in product(range(3),repeat=3):
  if next((x for x in g if x),0)!=1:continue
  if any(sum(a*b for a,b in zip(Z[i][3:],g))%3==0 for i in sig):continue
  H=A.T;R=[]
  for v,c in literal(lift(g)).items():
   if any((s.Matrix([v])*u)[0] for u in A.nullspace()):continue
   w,d=nums(H.gauss_jordan_solve(s.Matrix(v))[0])
   if d!=1 or min(w)<0:continue
   R.append((w,c));m=max(m,sum(w))
  CS.append((g,R))
 sigs.append((I,CS))

assert m==4
# Explicitly check that the three chosen representatives cover every 5-subset.
P=[tuple(W.index(list(map(abs,incidence(tuple(p[v] for v in c))))) for c in C)
   for p in permutations(range(4))]
assert {tuple(sorted(p[i] for i in k)) for p in P for k in SIG} == set(combinations(range(7),5))

G=m.bit_length()
profiles=profile(G)
def dot(a,b): return sum(x*y for x,y in zip(a,b))

seen=[]
for idx,(ineq,cases) in enumerate(sigs):
 for g,rows in cases:
  count=0
  for b,clusters in profiles.items():
   if not all(dot(a,b)>0 for a in ineq): continue
   count+=1
   for a,c in rows:
    length=dot(a,b)
    if length>0 and not (length & (length-1)) and len({r for x,r in zip(a,clusters) if x})==1:
     break
   else: raise AssertionError((idx,g,b))
  seen.append((idx,g,count))
assert seen==[(0,(1,1,1),160),(1,(1,2,1),63),(2,(1,2,0),72),(2,(1,2,1),72)]
print(f"{len(profiles)} gap profiles; feasible checked rows {seen}; {sum(x[2] for x in seen)} total.")

w=(1,1,6,6,1,25)
z=(1,1,1)
assert tuple(dot(w,x) for x in W)==(8,8,32,32,38,28,14)
spectrum=sorted({dot(w,v) for v in literal(lift(z))})
assert spectrum==[14,24,28,40,46,48,50,52,66,70,72,74,78,90,96,104,114]
assert not any(not n&(n-1) for n in spectrum)
print("Sharp four-cycle example, lifted spectrum:",spectrum)

# Stronger four-cycle classification: exactly three forcing subset orbits.
def four_records(A):
    D = 6 - A.rows
    for J in combinations(range(6), D):
        aug = A.col_join(s.Matrix([[int(i == j) for i in range(6)] for j in J]))
        if aug.det():
            break
    else:
        raise AssertionError("row rank")
    forms = [nums(row)[0] for row in aug.inv().tolist()]
    for _ in range(D):
        pos = [x for x in forms if x[-1] > 0]
        neg = [x for x in forms if x[-1] < 0]
        new = [x[:-1] for x in forms if not x[-1]]
        for p in pos:
            for n in neg:
                a = tuple(n[i]*p[-1]-p[i]*n[-1] for i in range(len(n)-1))
                f = reduce(gcd,a)
                new.append(tuple(x//f for x in a) if f else a)
        forms = list(set(new))
    return forms

orbits4 = sorted({min(tuple(sorted(p[i] for i in k)) for p in P)
                  for k in combinations(range(7),4)})
assert orbits4==[(0,1,2,3),(0,1,2,4),(0,1,4,5),(0,1,4,6),(0,4,5,6)]
positive4=[orbits4[i] for i in [1,3,4]]
profiles4={}
for gaps in product(range(4),repeat=3):
    ls=[0];blocks=[0]
    for gap in gaps:
        ls.append(ls[-1]+gap)
        blocks.append(blocks[-1]+(gap==3))
    for p in permutations(range(4)):
        profiles4[tuple(1<<ls[i] for i in p)]=tuple(blocks[i] for i in p)
counts4=[]
for sig in positive4:
    A=s.Matrix([W[i] for i in sig])
    ineq=four_records(A)
    assert all(sum(map(abs,x))<8 for x in ineq)
    for g in product(range(3),repeat=3):
        if next((k for k in g if k),0)!=1: continue
        if any(dot(Z[i][3:],g)%3==0 for i in sig): continue
        R=[]
        for v in literal(lift(g)):
            if any((s.Matrix([v])*u)[0] for u in A.nullspace()): continue
            q,den=nums(A.T.gauss_jordan_solve(s.Matrix(v))[0])
            if den==1 and min(q)>=0: R.append(q)
        count=0
        for b,cl in profiles4.items():
            if not all(dot(q,b)>0 for q in ineq): continue
            count+=1
            for q in R:
                z=dot(q,b)
                if z and not (z&(z-1)) and len({t for c,t in zip(q,cl) if c})==1:
                    break
            else: raise AssertionError((sig,g,b))
        counts4.append(count)

w4=(5,1,1,2,2,24); g4=(1,1,0)
assert tuple(dot(w4,x) for x in W)==(8,8,26,28,32,32,6)
assert sorted({dot(w4,v) for v in literal(lift(g4))})==[6,24,26,28,48,72,96]
print("Four-cycle profiles:",len(profiles4),"counts:",counts4)

# The cyclic proof covers arbitrary three-sheet permutation labels.
parity=[tuple(x%2 for x in z[3:]) for z in Z]
assert set(parity)==set(product(range(2),repeat=3))-{(0,0,0)}
assert all(any(dot(parity[j],v)%2 for j in ids)
           for ids in combinations(range(7),4) for v in parity)
