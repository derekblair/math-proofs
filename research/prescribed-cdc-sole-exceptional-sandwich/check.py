from itertools import combinations, product
from functools import cache
P=(0,2,1,3);Q=(0,3,1,2)
TS=[(0,1),((0,1),2),((0,1),(2,3)),(((0,1),2),((0,2),1))]
@cache
def loads(tree,c):
 if isinstance(tree,int):return {tuple(c if i==tree else 0 for i in range(6))}
 ans=set()
 for a,b in [(x,c^x) for x in (1,2,3) if x!=c]:
  for f,g in product(loads(tree[0],a),loads(tree[1],b)):ans.add(tuple(x^y for x,y in zip(f,g)))
 return ans
def wind(a,b,n,f):
 if n==0:return a==b
 if a==f or b==f:return False
 return a^(f if n%2 else 0)==b
def lbl(c,x):return tuple(c if i==x else 0 for i in range(6))
def merge(z,x,y):
 c=list(z);c[y]^=c[x];c[x]=0;return tuple(c)
def pairs(S):
 out={}
 for a,b in combinations(S,2):
  p=tuple(i for i in range(6) if a[i]!=b[i])
  if len(p)==2:out.setdefault(p,set()).add(a[p[0]]^b[p[0]])
 return out
# Any single mark-pair in a permitted exceptional support enables an elementary split change.
for i,k in enumerate((2,3,4,3)):
 assert set(pairs(loads(TS[i],1)))==set(combinations(range(k),2))
# The repeated type-3 lower profile already has full fibre without any surrounding sites.
for x,y in combinations(range(3),2):
 d={}
 for z in loads(TS[3],1):d.setdefault(merge(z,x,y),set()).add(z[x])
 assert max(map(len,d.values()))==4

def candidate(t,x,y,L,R,g,h):
 # Absolute colours, first outside stem fixed 1, last outside stem d.
 lo=lbl(g if L==1 else 0,4);hi=lbl(h if R==1 else 0,5)
 bag={}
 for a,b,c,e,d in product((1,2,3),repeat=5):
  if a==1 or b==c or e==d or not wind(a,b,L,g) or not wind(c,e,R,h):continue
  for q in loads(TS[t],b^c):
   z=tuple(i^j^k^u^v for i,j,k,u,v in zip(q,lbl(1^a,x),lbl(e^d,y),lo,hi))
   key=(d,merge(z,x,y))
   bag.setdefault(key,{})[z[x]]=(a,b,c,e,d,q)
 return next((v for _,v in sorted(bag.items()) if len(v)==4), None)

wit=[]
for t,k in enumerate((2,3,4)):
 for x,y in product(range(k),repeat=2):
  if x==y:continue
  for L,R in product(range(3),repeat=2):
   hit=next(((g,h,q) for g,h in product(range(1,4),repeat=2) if (q:=candidate(t,x,y,L,R,g,h)) is not None),None)
   yes=t!=2 or x//2==y//2
   assert bool(hit)==yes
   if yes:
    g,h,loads4=hit
    wt=[(a,b,c,e,d,list(q)) for a,b,c,e,d,q in (loads4[i] for i in range(4))]
    wit.append((t,x,y,L,R,g,h,wt))
assert len(wit)==108
def lns(x):
 if isinstance(x,int):return str(x)
 if isinstance(x,tuple):return '('+', '.join(map(lns,x))+')'
 return '['+', '.join(map(lns,x))+']'
rows=',\n'.join(lns(x) for x in wit)
if __name__=='__main__':
 from pathlib import Path
 Path('CertificateRows.txt').write_text(rows+'\n')
 print('108 literal ambient sandwich fibre cases, 72 cross-type4 fixed-gap tests, and repeated type3 fibre verified')
