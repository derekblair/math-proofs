from itertools import permutations,combinations
from collections import defaultdict
from functools import cache
from random import Random
from pair3 import join
from gen3 import bits
R=Random(21093)
F=open('major1');n,m=map(int,next(F).split())
T=[tuple(map(int,next(F).split()[1:])) for _ in range(n)]
G=open('signature1');n2,m2=map(int,next(G).split());assert (n,m)==(n2,m2)
U=[list(map(int,next(G).split()[2:])) for _ in range(n)]
Q=[]
for l in G:
 i,j,c,*R0=map(int,l.split());assert len(R0)==2*c
 if len(T[i])+len(T[j])<=11:Q.append((i,j,set(zip(R0[::2],R0[1::2]))))
assert len(Q)>100
def project(D,left):
 n=len(D);p=list(range(n))
 F=defaultdict(list);L=[]
 for q in permutations(p):
  S=0
  for x in q:
   if D[x]&~S:break
   S|=1<<x
  else:
   pos=tuple(q.index(i) for i in p)
   F[pos[:3]].append(pos)
   if pos[0]<pos[1]<pos[2]:L.append((pos,q))
 A={}
 for i,j in permutations(p,2):
  if D[i]>>j&1 or D[j]>>i&1:continue
  A[i,j]=tuple(3*sum(p[i]<p[j] for p in H)-2*len(H) for H in F.values())
 @cache
 def possible(e,d):
  X,Y=A[e],A[d]
  if any(x>0 and y>0 for x,y in zip(X,Y)):return True
  P=[(x,-y) for x,y in zip(X,Y) if x>0]
  Q=[(y,-x) for x,y in zip(X,Y) if y>0]
  return any(a*c>b*d for a,b in P for c,d in Q)
 res=set()
 for pos,q in L:
  E=[e for e in A if pos[e[0]]<pos[e[1]]]
  if not all(max(A[e])>0 for e in E) or not all(possible(e,d) for e,d in combinations(E,2)):continue
  a=b=0
  for z in q:
   if z<left:a=a*8+z
   if z<3 or z>=left:b=b*8+(z if z<3 else z-left+3)
  res.add((a,b))
 return res
S=R.sample(Q,100)
for i,j,e in S:
 D=join(T[i],T[j]);assert e==project(D,len(T[i])),(i,j,e,project(D,len(T[i])))
print('literal majority rankings versus projected C++ tables:',len(S),'edges',sum(len(E) for i,j,E in S),'compatible signature tuples')
