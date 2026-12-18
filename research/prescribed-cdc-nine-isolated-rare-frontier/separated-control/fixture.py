from itertools import combinations,product
from functools import lru_cache
def build():
 E=[(i,i+1) for i in range(6)]
 tags=[]
 f=[0,0,1,2,3,4,5,6,6]
 pair=[(a,b) for a,b in combinations(range(5),2) if (a,b)!=(0,1)]
 L={}
 for i,(j,(x,y)) in enumerate(zip(f,pair)):
  v=10+i; u,w=20+2*i,21+2*i
  tags.append((j,v));E.extend(((u,v),(w,v)));L[u]=x;L[w]=y
 for t,(v,w) in enumerate(tags):
  if t not in (0,3,5,7):E.append((v,w));continue
  z=40+t;l=50+t
  E.extend(((v,z),(z,w),(z,l)));L[l]=5
 for i,m in [(0,0),(4,1)]:
  E.remove((i,i+1));u=60+i;v=70+i
  E.extend([(i,u),(u,i+1),(u,v)]);L[v]=m
 return E,L
def adj(E):
 A={}
 for u,v in E:A.setdefault(u,[]).append(v);A.setdefault(v,[]).append(u)
 return A
def mincut(E,L):
 A=adj(E)
 @lru_cache(None)
 def p(x,y,S,h):
  if x in L:return ((S>>L[x])&1)!=h
  return min((k!=h)+sum(p(u,x,S,k) for u in A[x] if u!=y) for k in (0,1))
 r=0
 V=[min(sum(p(u,r,S,h) for u in A[r]) for h in (0,1)) for S in range(1,32)]
 return min(V),V
def solve(E,L):
 A=adj(E)
 @lru_cache(None)
 def P(x,y,h):
  if x in L:return {h<<(2*L[x]):[(x,y,h)]}
  a,b=(u for u in A[x] if u!=y)
  s={}
  for j in (1,2,3):
   if h==j:continue
   for p,F in P(a,x,j).items():
    for q,G in P(b,x,h^j).items():
     s[p^q]=[(x,y,h)]+F+G
  return s
 r=next(iter(L)); n=A[r][0]
 return P(n,r,1).get(1<<(2*L[r]),[])
if __name__=='__main__':
 E,L=build();score,V=mincut(E,L);print(score,V)
 W=solve(E,L);print('witness physical edges',len({frozenset((u,v)) for u,v,h in W}),'of', len(E));print(W)
