from functools import cache
from itertools import product
from collections import Counter
from sys import argv
D=int(argv[1]); H=int(argv[2])
@cache
def tr(w):
 s=[{0},set(),set()]
 for a in w:
  n=[set(),set(),set()]
  for c,t in enumerate(s,1):
   for e in range(1,4):
    if c!=e:n[e-1].update(z^((c^e)<<(2*a)) for z in t)
  s=n
 return tuple(map(frozenset,s[:2]))
@cache
def compat(w):
 s,t=tr(w); A=range(max(w)+1); R=[]
 for l in range(0,min(len(w)-1,D)+1):
  for g in product(A,repeat=l):
   p,q=tr(g)
   if p<=s and q<=t:R.append(g)
 return R
@cache
def trim(w,marks):
 z=list(dict.fromkeys(w));w=tuple(z.index(x) for x in w); marks=tuple(z.index(x) for x in marks)
 def issub(g):
  j=0
  for a in g:
   if j<len(marks) and a==marks[j]:j+=1
  return j==len(marks)
 # Compute one witness in fixed length/lex order.
 return next((g for g in compat(w) if issub(g)), None)

cur=[((),())]
while cur:
 counts=Counter(len(p) for w,p in cur)
 print(len(cur[0][0]), *(counts[i] for i in range(H+1)), flush=True)
 nxt=[]
 for w,P in cur:
  for a in range(min(max(w,default=-1)+2,6)):
   v=w+(a,)
   for p in (() if len(P)>=H else (len(w),))+(None,):
    Q=P+((p,) if p is not None else ())
    for i in range(len(v)-2,-1,-1):
     marks=tuple(v[j] for j in Q if j>=i)
     if (g:=trim(v[i:],marks)) is not None:break
    else:nxt.append((v,Q))
 cur=nxt
