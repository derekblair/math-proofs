from collections import deque
from itertools import product
from pathlib import Path
from hashlib import sha256
import sys

# The entire small catalogue is independently matched to literal trees.
trees=(1,((1,2),(1,2)),(2,((1,2),(1,2))),(1,((1,2),(1,2))),((1,2),((1,2),(1,2))),((2,(1,2)),((1,2),(1,2))),((1,(1,2)),((1,2),(1,2))),(((1,2),(1,2)),((1,2),(1,2))),(2,(1,2)),2,(1,(1,2)),(1,2))
hues=(1,2,3)
def leafs(t,c=1):
 if isinstance(t,int):
  return {(c,0)} if t==1 else {(0,c)}
 return {(a^d,b^e)for s in hues if s!=c for (a,b),(d,e) in product(leafs(t[0],s),leafs(t[1],c^s))}
def cut(t,i,p):
 if isinstance(t,int):return (i>>(t-1)&1)!=p
 return min((p!=s)+cut(t[0],i,s)+cut(t[1],i,s)for s in (0,1))
def raw_cap(t):
 return tuple(min(cut(t,(i>>1)&3,0),4) for i in range(16))
def raw_prof(t):
 return frozenset((0,a,b,1^a^b)for a,b in leafs(t))
literal={(raw_prof(t),raw_cap(t))for t in trees}
observed=set()
data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7'
for line in data.decode().splitlines():
 f,d=line.split();D=list(map(int,d))
 s=[i for i in range(4)if D[1<<i]]
 if len(s)>2:continue
 p=[]
 h=int(f,16)
 for w in range(64):
  if h>>w&1:
   a,b,c=(w>>k&3 for k in (0,2,4));p.append((a,b,c,1^a^b^c))
 for r in __import__('itertools').permutations(range(4)):
  if any(r[i] in s for i in (0,3)):continue
  Q=tuple(D[sum((i>>j&1)<<r[j]for j in range(4))] for i in range(16))
  observed.add((frozenset(tuple(v[i]for i in r)for v in p),Q))
assert literal==observed and len(literal)==12

P={k:{i:j for i,j in zip((0,1,2,3),(0,k,*[h for h in hues if h!=k]))}for k in hues}
def normalize(records,start):
 return {(P[start][c],P[start][w],P[start][v])for c,w,v in records}
letters=[(int(i not in (0,9)), 1 if i==0 else 2 if i==9 else 3,
          [leafs(t,c)for c in range(1,4)],[[cut(t,m,s)for s in (0,1)]for m in range(4)])
         for i,t in enumerate(trees)]
base=(0,0,frozenset({(1,0,0)}),tuple(int(p!=q)for m in range(4)for p,q in product(range(2),repeat=2)))
layer=[base];seen={base};levels=[]
while layer:
 levels.append(len(layer));nxt=[]
 for (h,S,R,K) in layer:
  for j,mask,F,T in letters:
   if h+j>1:continue
   W=frozenset(
     (out,x^a,y^b)for stem in (2,3)for out,x,y in normalize(R,stem)for a,b in F[(1^stem)-1])
   V=tuple(min(4,min((l!=s)+T[m][s]+K[4*m+2*s+r]for s in range(2)))for m in range(4)for l,r in product(range(2),repeat=2))
   z=(h+j,S|mask,W,V)
   if z not in seen:seen.add(z);nxt.append(z)
 layer=nxt
assert levels==[1,12,21,22,12,6,7,6,3]

def unpack(s):
 return {(int(s[j+1]),int(s[j],16)&3,int(s[j],16)>>2)for j in range(0,len(s),2)}
def pack(F,E):
 return ''.join(f'{a+4*b:x}{s}'for s,a,b in sorted(F,key=lambda x:(x[1]+4*x[2],x[0]))),''.join(map(str,E))
N='51627392d3'; W='23325162738392a1c2d3f1'
families=((N,'0112122112212110'),(W,'0112222222222110'))
pairs=[]
for (a,m,A,K),(b,p,B,H) in product(seen,repeat=2):
 if a+b>1 or (m|p)!=3 or any(K[i]+H[i]<4 for i in (4,8,12)):continue
 pairs.append((A,K,B,H))
assert len(pairs)==3407

def glue(A,K,B,H,F,D):
 I=set()
 # Explicit boundary colors and equal-load intersection on the removed pair.
 for end in hues:
  b_rev=normalize(B,end)
  for p,q in product(hues,repeat=2):
   U={(x,y)for c,x,y in A if c==p}
   V={(x,y)for c,x,y in b_rev if c==q}
   if U&V:I.update((end,r,s)for c,r,s in normalize(F,p)if c==q)
 E=tuple(min(2,min(K[4*n+2*l+s]+D[4*m+2*s+t]+H[4*n+2*r+t]
         for n in range(4)for s,t in product(range(2),repeat=2)))
         for m in range(4)for l,r in product(range(2),repeat=2))
 return pack(I,E)

for f,d in families:
 F=unpack(f);D=list(map(int,d))
 T={glue(A,K,B,H,F,D)for A,K,B,H in pairs}
 should={(f,d)} if f==W else {('51627392a1d3f1',d),('627392a1d3f1',d)}
 assert T==should
 # Generate an arbitrary-length singleton capped transfer closure directly.
 a=(frozenset({(1,0,0)}),base[3]);stack=[a]
 for n in range(1,6):
  R,K=a
  R=frozenset((s,x^(t^s),0)for t,x,y in R for s in hues if t!=s)
  K=tuple(min(2,min((i!=p)+(m&1!=p)+a[1][4*m+2*p+j] for p in range(2)))
            for m in range(4)for i,j in product(range(2),repeat=2))
  a=(R,K);stack.append(a)
 assert stack[2:]==[stack[2]]*4
 R,K=stack[2];g=glue(R,K,R,K,F,D);assert g==((f,d) if f==W else ("51627392a1d3f1",d))
 print('independent target',len(F),'shell types',len(T),'singleton result',g)
print('complete physical twig basis 12; backward shell closure 90; complement-cut pairs 3407 per target')
