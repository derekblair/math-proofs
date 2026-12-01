from itertools import product
from collections import Counter
def edge(f):return tuple(zip(f,f[1:]+f[:1]))
def graph(fs):
 g={}
 for f in fs:
  for a,b in edge(f):g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
 return g
TARGET={4,8,16,32}
def dyad(g):
 def rec(a,b,s):
  if len(s) in TARGET and a in g[b]:return True
  return len(s)<32 and any(rec(a,c,s|{c}) for c in g[b] if c>a and c not in s)
 return any(rec(a,a,{a}) for a in g)
A=[set(),set(),set(),{3},{1,2},{1,2,5},{1,3,4,6},{2,3,4,5,7}]
def chords(g,r):
 def rec(a,b,s,j):
  for c in g[b]-s:
   if c<=r:
    if c<=a:continue
    d=min(c-a,15-c+a)
    if j==1 and d==1:continue
    if d not in A[j]:return False
   elif j<7 and not rec(a,c,s|{c},j+1):return False
  return True
 return all(rec(a,a,{a},1) for a in range(r+1))
def solve(F,R):
 cut=[0]
 for k in R:cut.append(cut[-1]+k)
 r=cut[-1];n=r+5
 fs=[]
 for k,(f,span) in enumerate(zip(F,R)):
  w=f-span-3; assert w>=0
  fs.append(tuple(range(cut[k],cut[k+1]+1))+(r+k+2,)+tuple(range(n,n+w))+(r+k+1,));n+=w
 ans=Counter()
 for e in (None,*product(edge(fs[0]),edge(fs[2]))):
  lookup=list(range(n))
  def rt(a):
   while lookup[a]!=a:a=lookup[a]
   return a
  if e is not None:
   a,b=e
   for x,y in zip(a,b[::-1]):
    x,y=rt(x),rt(y);lookup[max(x,y)]=min(x,y)
  if any(rt(x)!=x for x in range(r+5)):continue
  zz=[tuple(map(rt,f)) for f in fs]
  if any(len(set(f))!=len(f) for f in zz):continue
  if any(tuple(x for x in f if x<=r)!=tuple(range(cut[k],cut[k+1]+1)) for k,f in enumerate(zz)):continue
  if any(len(set(zz[i])&set(zz[j]))!=(0 if i==0 and j==2 and e is None else 2) for i,j in ((0,1),(0,2),(1,2))):continue
  g=graph(zz)
  if max(map(len,g.values()))>3:continue
  ans['model']+=1
  if dyad(g):continue
  ans['no dyad']+=1
  if not chords(g,r):continue
  ans['survive']+=1
 return tuple(ans[x] for x in ('model','no dyad','survive'))
if __name__=='__main__':
 q={5:[1],6:[1,2,3],7:[1,2],9:[1,2,3]}
 for F in product(q,repeat=3):
  if sum(F)!=20:continue
  for R in product(*(q[x] for x in F)):
   a=solve(F,R)
   if a[-1]:print(F,R,a)
