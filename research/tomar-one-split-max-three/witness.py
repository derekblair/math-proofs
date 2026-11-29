import json
from itertools import combinations,product,permutations
from collections import Counter
from pathlib import Path
def bits(x):
 while x:
  b=x&-x;x-=b;yield b.bit_length()-1
def chart(masks):
 P=[p for p in product(range(3),repeat=3)if next((a for a in p if a),0)==1]
 def dot(x,y):return sum(a*b for a,b in zip(x,y))%3
 L=[set(i for i,p in enumerate(P)if dot(p,q)==0)for q in P]
 def sig(M,c):return tuple(i for i,m in enumerate(M)if c in m)
 M=[set(bits(m))for m in masks]
 a=[sig(M,c)for c in range(13)]
 for r in permutations(range(13),len(M)):
  x=[L[c]for c in r]
  b=[sig(x,c)for c in range(13)]
  if sorted(a)!=sorted(b):continue
  A=[None]*13
  for v in set(a):
   for j,k in zip([c for c in range(13)if a[c]==v],[c for c in range(13)if b[c]==v]):A[j]=P[k]
  return A,[P[t]for t in r]
 raise ValueError(masks)

def read(path,TD):
 T0=list(map(int,TD.read_text().split()));T=[tuple(T0[i+j+1]+9*j for j in range(3))for i in range(0,324,4)]
 L=path.read_text().splitlines()
 for h,s in enumerate(L):
  if not s.startswith(('POTENTIAL THREE:','CROSS THREE:')):continue
  I=h+1
  m=list(map(int,s.split()[2:]))
  K=[list(map(int,L[I+t].split()))for t in range(3)]
  O=list(map(int,L[I+3].split()[1:]));assert len(O)==12
  C=[]
  for j in range(3):
   C.append([O[3*r+j]for r in range(4)])
  I+=4
  base=[T[9*r:9*r+9]for r in range(9)]+[[]for r in range(4)]
  for f in range(3):
   for r in range(4):
    base[9+C[f][r]]+=[tuple(9*f+i for i in bits(b))for b in K[f][3*r:3*r+3]]
  R=[]
  for j in range(3):
   assert L[I].startswith('mask '+str(m[j])+' ')
   I+=1; B=[]
   for line in L[I:I+9]:
    p,q=line.split(':')
    A=[T[t]for t in map(int,p[:-1].split(','))]
    A+=[tuple(9*f+i for i in bits(b))for f,b in enumerate(map(int,q.split()))]
    B.append(A)
   I+=9;R.append(B)
  yield base,m,R,K

def check(base,m,R):
 T=sum(base,[]);Z={t:i for i,B in enumerate(base) for t in B}
 assert len(T)==len(Z)==117
 assert Counter(e for t in T for e in combinations(t,2))==Counter(combinations(range(27),2))
 assert len(set(m))==3
 assert all((a&b).bit_count()==1 for a,b in combinations(m,2))
 assert all(sorted(p for t in B for p in t)==list(range(27))for B in base)
 for x,Y in zip(m,R):
  required=set(r for r in range(13)if not x>>r&1)
  assert len(Y)==9
  L=sum(Y,[]);E=[t for t in T if Z[t] in required]
  assert Counter(L)==Counter(E)
  for B in Y:
   assert sorted(p for t in B for p in t)==list(range(27))
   assert sorted(Z[t] for t in B)==sorted(required)
 assert all(len(set(a)&set(b))<=1 for X,Y in combinations(R,2)for a in X for b in Y)


def component_sizes(base,mask):
 A=[set()for _ in range(27)]
 for i,R in enumerate(base):
  if mask>>i&1:
   for t in R:
    for p in t:A[p].update(t)
 U=set(range(27));S=[]
 while U:
  C={min(U)};V=list(C)
  for p in V:
   for q in A[p]-C:C.add(q);V.append(q)
  S.append(len(C));U-=C
 return sorted(S)

def check_file(lg):
 name=lg.name.removesuffix('.log'); source=Path('inputs')/name
 out=[]
 for base,m,R,_ in read(lg,source):
  check(base,m,R)
  assert m[0]&m[1]&m[2]
  L,N=chart(m)
  assert all(component_sizes(base,x)==[9,9,9]for x in m)
  out.append((base,m,R,L,N))
 return out

if __name__=='__main__':
 import sys
 for x in sys.argv[1:]:
  Z=check_file(Path(x))
  assert Z
  print(x,'validated positive structures',len(Z))
