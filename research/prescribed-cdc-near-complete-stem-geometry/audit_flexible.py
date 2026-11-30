from collections import Counter
from functools import cache
from itertools import combinations,permutations,product
G=tuple(combinations(range(6),2))[1:]
D=3*2**20
V=tuple(tuple((0,2,1,3)[q[i]^q[j]] for i,j in G)
        for z in product(range(4),repeat=5) if any(z) for q in [(0,*z)])
trans=tuple(tuple(G.index(tuple(sorted((p[i],p[j])))) for i,j in G)
     for a in ((0,1),(1,0)) for b in permutations(range(2,6)) for p in [a+b])
@cache
def weight(R):
 S=[c for c in R if c]
 x=0
 for c in S:x^=c
 if not S:return D
 if len(S)==1:return D//3
 return D//(3*2**(len(S)-2+int(bool(x or len(S)>=3 and len(set(S))==1))))
def canon(S,P=()):
 return min((tuple(sorted(p[i] for i in S)),tuple(sorted(p[i] for i in P))) for p in trans)
@cache
def compute(S,P=()):
 F=set(S)|set(P)
 rows=[]
 for r in V:
  J=tuple(r[i] for i in S);R=tuple(r[i] for i in range(14) if i not in F and r[i])
  if not P:w=weight(R)
  else:
   x,y=(r[i] for i in P)
   if not (x or y):w=weight(R)
   elif x==y:w=0
   else:
    H=[x^y] if x and y else [a for a in (1,2,3) if a!=(x|y)]
    w=min(weight(R+(x,y)),sum(weight(R+(a,)) for a in H)//2)
  rows.append((J,w))
 best=10**20;arg=None
 for y in product(range(1,4),repeat=len(S)-1):
  paint=(1,*y)
  n=sum(w for r,w in rows if all(not a or a==b for a,b in zip(r,paint)))
  if n<best:best=n;arg=paint
 return best,arg
def flexible_test():
 ok=Counter();mx=Counter();bad=[]
 for k in (1,2,3):
  for S in combinations(range(14),k):
   n,_=compute(*canon(S))
   mx[k]=max(mx[k],n);ok[k]+=(n<D)
   if n>=D and k==2:bad.append(S)
 assert mx=={1:3632640,2:3653632,3:2693120} and ok=={1:0,2:88,3:364}
 assert set(bad)=={(8,13),(9,12),(10,11)}
 A=0;B=0;u=0;v=0
 for q in range(14):
  for i,j in combinations([x for x in range(14) if x!=q],2):
   w,_=compute(*canon((q,),(i,j)))
   u=max(u,w);A+=(w<D)
   flex=set(G[q]);a,b=map(set,(G[i],G[j]))
   expected=not(not flex&{0,1} and not a&b and a|b==flex|{0,1}
       and len(a&{0,1})==1 and len(b&{0,1})==1)
   assert (w<D)==expected
 for S in bad:
  for i,j in combinations([x for x in range(14) if x not in S],2):
   w,_=compute(*canon(S,(i,j)))
   v=max(v,w);B+=(w<D)
 assert (A,B,u,v)==(1080,198,3192832,2879488)
 print('independent fixed-hue results',dict(ok),dict(mx),'mixed success counts',A,B)
if __name__=='__main__':flexible_test()
