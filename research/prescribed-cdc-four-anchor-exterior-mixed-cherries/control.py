from functools import cache
from itertools import product,combinations
from random import Random
r=Random(161)
def fold(t):
 if isinstance(t,int):return {t}
 return fold(t[0])|fold(t[1])
def mono(t):
 k=fold(t)
 if len(k)==1:return next(iter(k))
 return (mono(t[0]),mono(t[1]))
@cache
def profile(t,s):
 if isinstance(t,int):return {tuple(s if i==t else 0 for i in range(6))}
 A,B=t
 return {tuple(x^y for x,y in zip(f,g)) for a in (1,2,3) if a!=s
         for f,g in product(profile(A,a),profile(B,s^a))}
def cls(t,replace_pairs):
 if isinstance(t,int):return 0 if t==1 else t
 if t==(0,1) and replace_pairs:return 0
 return tuple(cls(a,replace_pairs) for a in t)
def num_cherries(t):
 if isinstance(t,int): return []
 a,b=t
 if isinstance(a,int) and isinstance(b,int):
  assert a!=b
  return [tuple(sorted((a,b)))]
 return num_cherries(a)+num_cherries(b)
def cuts(t,mask):
 if isinstance(t,int):
  return (999,0) if mask>>t&1 else (0,999)
 a,b=cuts(t[0],mask);c,d=cuts(t[1],mask)
 return (min(a,b+1)+min(c,d+1), min(a+1,b)+min(c+1,d))
def random_tree(ls):
 if len(ls)==1:return ls[0]
 j=r.randrange(1,len(ls));return (random_tree(ls[:j]),random_tree(ls[j:]))
for t in range(48):
 A=[]
 for j in range(4):
  L=[2,3,4,5]+[r.randrange(2,6) for _ in range(t%4)]
  r.shuffle(L)
  w=random_tree(L)
  mix=((0,(0,0)),(1,1))
  A.append((mix,w) if j%2 else (w,mix))
 for q in A:
  n=mono(q)
  assert all(profile(q,c)==profile(n,c) for c in (1,2,3))
  assert (0,1) in num_cherries(n)
 B=[cls(mono(a),True) for a in A]
 assert all(fold(q)=={0,2,3,4,5} for q in B)
 # The auxiliary unrooted cut has two ends; use an edge-cost join of the two rooted sides.
 for m in range(1,64):
  if m&2 or (m&61)==61:continue
  if not m&61:continue
  u=cuts((B[0],B[1]),m);v=cuts((B[2],B[3]),m)
  assert min(u[i]+v[j]+(i!=j) for i,j in product((0,1),repeat=2))>=4
print('48 literal four-anchor fixtures: all mono contraction loads exact; all marked cut bounds survive four selected pair collapses')
