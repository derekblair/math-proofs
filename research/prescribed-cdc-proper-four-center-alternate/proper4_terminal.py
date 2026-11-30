from itertools import combinations_with_replacement, permutations, product
from functools import cache
from collections import defaultdict, Counter
import sys,os
sys.path.insert(0,os.path.dirname(__file__))
from support3_independent import frontier, cutLookup, relabel
PERMS=list(permutations(range(3)))
P4=list(permutations(range(4)))
AX=((0,1,2,3),(0,2,1,3),(0,3,1,2))
def bits(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1
def oldWord(x):
 return x|((1^(x&3)^((x>>2)&3)^((x>>4)&3))<<6)
SIGN={}
for p in P4:
 SIGN[p]=[sum(1<<p[i] for i in range(4) if (m>>i)&1) for m in range(16)]
def read_old(fp,rule):
 D=defaultdict(dict)
 for l in open(fp):
  a,c=l.split();k=list(map(int,c));S=sum(1<<i for i in range(4) if k[1<<i]!=0)
  assert S
  if S!=15:continue
  loads=tuple(oldWord(x)for x in bits(int(a,16)))
  for p in P4:
   f=frozenset(relabel(x,p,AX[0]) for x in loads)
   cp=[0]*16
   for i,j in enumerate(SIGN[p]):cp[j]=k[i]
   if rule=='envelope':
    old=D[S].get(f,(0,)*16)
    D[S][f]=tuple(max(a,b)for a,b in zip(old,cp))
   else:
    D[S][f,tuple(cp)]=tuple(cp)
 return D[15]
def read_new(fp):
 D={}
 for l in open(fp):
  s,f,c=l.split();S=int(s);a=int(f,16);C=int(c,16)
  if S!=15:continue
  d={}
  for m in range(1,8):
   d[m]=C>>(8*(m-1))&7;d[15^m]=C>>(8*(m-1)+4)&7
  d[0]=0;d[15]=1
  flip=lambda x:(x//8,x&7)
  inter=lambda x:sum((((flip(x)[0]>>i&1)*2)+(flip(x)[1]>>i&1))<<(2*i) for i in range(3))
  f=frozenset(oldWord(inter(x))for x in bits(a))
  cp=tuple(d[m]for m in range(16));D[f,cp]=cp
 return D
def build_patterns(n,m):
 for w in combinations_with_replacement(range(1,8),6):
  if w!=min(tuple(sorted(sum((x>>i&1)<<p[i]for i in range(3))for x in w))for p in PERMS):continue
  S=[tuple(i for i,x in enumerate(w)if x>>j&1)for j in range(3)]
  S=tuple(sorted(S,key=lambda s:(len(s),s)))
  if all(S) and len(S[2])==4 and sum(len(q)==4 for q in S)==n:yield w,S
@cache
def local_map(q,m):
 return sum(1<<i for i,j in enumerate(q)if m>>j&1)
@cache
def emb(q,k):
 n=len(q)
 if n<4:
  return [(tuple(relabel(x,q,AX[k-1])for x in r[1]), tuple(y for m in range(1,32)for y in cutLookup(r,m,q)))for r in small[(1<<n)-1]]
 return [(tuple(relabel(x,q,AX[k-1])for x in f),tuple(y for m in range(1,32)for v in [local_map(q,m)] for y in (C[v],C[15^v])))for f,C in bulk]
def term(S):
 A,B,C=[emb(q,k)for k,q in enumerate(S,1)]
 lo=[[0]*5 for _ in range(62)]; col={}; allc=(1<<len(C))-1
 for i,(f,c) in enumerate(C):
  u=1<<i
  for x in f:col[x]=col.get(x,0)|u
  for j,x in enumerate(c):
   for r in range(x+1,5):lo[j][r]|=u
 count=0; ghosts=0
 for f,c in A:
  for g,d in B:
   q=allc
   for j,(u,v) in enumerate(zip(c,d)):
    if u+v<4:q&=~lo[j][4-u-v]
    if not q:break
   if not q:continue
   count+=q.bit_count()
   for x,y in product(f,g):
    q&=~col.get(x^y,0)
    if not q:break
   if q:
    ghosts+=q.bit_count()
    if ghosts==1:print('FIRST GHOST',S,f,g,C[next(bits(q))],flush=True)
 return count,ghosts
if __name__=='__main__':
 small=frontier()
 io=sys.argv[1];n=int(sys.argv[2]);method=sys.argv[3]
 if method=='new':D=read_new(io)
 else:D=read_old(io,method)
 if method=='envelope':bulk=list(D.items())
 else:bulk=[(X[0],Y)for X,Y in D.items()]
 print('large roster',len(bulk),flush=True)
 T=Counter()
 for W,S in build_patterns(n,method):
  c,g=term(S)
  print(W,tuple(map(len,S)),c,g,flush=True);T[(tuple(map(len,S)),bool(g))]+=1
 print(T,flush=True)
