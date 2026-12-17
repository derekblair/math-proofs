"""Independent exact finite controls for the two-cherry edit."""
import itertools
from collections import deque
core = 18
a,b = 18,19
marks = tuple(range(18,23))
word = (20,21,22,18,20,21,22,19)*2
E = [(i,i+1) for i in range(17)] + [
 (0,a),(0,b),*((i,z) for i,z in enumerate(word,1)),(17,a),(17,b)]
C = ((17,18,0),(35,36,16))
assert len(E)==37 and all(E[i][1]==a and E[j][1]==b for i,j,k in C)
def flows():
 for choice in itertools.product((0,1),repeat=18):
  f=[0]*len(E)
  f[0]=1
  f[17],f[18]=((2,3),(3,2))[choice[0]]
  for i in range(1,17):
   z=tuple(c for c in (1,2,3) if c!=f[i-1])
   f[i],f[18+i]=z[choice[i]],z[1-choice[i]]
  z=tuple(c for c in (1,2,3) if c!=f[16])
  f[35],f[36]=z[choice[17]],z[1-choice[17]]
  yield f
def sums(f):
 s=[0]*(core+5)
 for (u,v),c in zip(E,f):
  s[u]^=c
  s[v]^=c
 return s
def path(f,colors):
 p={a:None}
 Q=deque([a])
 while Q and b not in p:
  x=Q.popleft()
  for i,(u,v) in enumerate(E):
   if f[i] not in colors:continue
   if u==x:u,v=v,u
   if v==x and u not in p:
    p[u]=(x,i);Q.append(u)
 assert b in p
 r=[];x=b
 while x!=a:
  x,i=p[x];r.append(i)
 return r
def swap_cherry(f,ch):
 i,j,k=ch;f[i],f[j]=f[j],f[i]
def minimum_cut(s,t):
 R=[[0]*23 for _ in range(23)]
 for u,v in E:
  R[u][v]+=1;R[v][u]+=1
 flow=0
 while True:
  Q=deque([s]);prev={s:s}
  while Q and t not in prev:
   u=Q.popleft()
   for v,c in enumerate(R[u]):
    if c and v not in prev:prev[v]=u;Q.append(v)
  if t not in prev:return flow
  v=t
  while v!=s:
   u=prev[v];R[u][v]-=1;R[v][u]+=1;v=u
  flow+=1
assert [minimum_cut(a,t) for t in marks[1:]]==[4]*4
count=0
for f in flows():
 s=sums(f);d=s[a];c=f[C[0][2]]
 if not d or d==c or s[b]!=d or any(s[20:]) or f[C[1][2]]!=c:continue
 if (f[C[0][0]]==d)==(f[C[1][0]]==d):continue
 count+=1
 swap_cherry(f,C[0]);d^=c
 assert d!=0 and sums(f)[a]==sums(f)[b]==d
 assert (f[C[0][0]]==d)==(f[C[1][0]]==d)
 P=path(f,{c,d})
 assert not all(k in P for i,j,k in C)
 for i in P:f[i]^=c^d
 assert sums(f)[a]==sums(f)[b]==c
 swap_cherry(f,next(ch for ch in C if ch[2] not in P))
 assert not any(sums(f)) and all(x in (1,2,3) for x in f)
assert count>0
print("robust 5-mark fixture; exact equal-stem opposite-orientation edits checked:",count)
