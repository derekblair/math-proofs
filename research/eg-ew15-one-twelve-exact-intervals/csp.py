from functools import cache
from collections import Counter
from itertools import combinations,accumulate,product
from pathlib import Path
from pair import solve
import sys
NUM=(5,6,7,9,10,11,12)
NON12=(1<<6)-1
Z=1<<6
TURN={}
for p in ('MAX11.log','ONE12.log'):
 for l in Path(p).read_text().splitlines():
  w,a,b,c,m=l.split()
  if int(m):TURN[tuple(1<<'5679XYZ'.index(x) for x in w)]=int(m)
WORDS=tuple(tuple(w for w,m in TURN.items() if m>>i&1) for i in range(4))
DOM={}
for r in range(1,7):
 DOM[r]=sum(1<<i for i,n in enumerate(NUM) if r<=n//2 and n-2*r!=1)
assert tuple(DOM.values())==(127,126,122,112,80,64)
def bits(x):
 while x:
  t=x&-x;x-=t;yield t
def val(bit):return NUM[bit.bit_length()-1]
@cache
def rowmode(mode,R):
 return tuple(w for w in WORDS[mode] if all(a&DOM[r] for r,a in zip(R,w)))
@cache
def pairmode(r,q,d):
 return tuple((a,b) for a,b in product(bits(DOM[r]),bits(DOM[q])) if not (a==b==Z) and solve(r,val(a),d,q,val(b)) is not None)
def setup(G):
 B=tuple(accumulate((0,)+G[:-1]))
 assert len(B)==15 and all(b+15 not in B for b in B if b<15)
 F=tuple(next(j for j,(a,g) in enumerate(zip(B,G)) if (i-a)%30<g) for i in range(30))
 def e(i,s):return F[(i+15*s)%30]
 def s(i):return int(i%30 in B)
 tabs=[]
 for i in range(15):
  si=s(i)
  assert e(i-1,si)==e(i,si) and e(i-1,1-si)!=e(i,1-si)
  J=(e(i-1,si),e(i-1,1-si),e(i,1-si),e(i-2,1-s(i-1)),e(i+1,1-s(i+1)))
  inc=set(e(j,k) for j in (i-2,i-1,i,i+1) for k in (0,1) if (j,k) not in ((i-2,s(i-1)),(i+1,s(i+1))))
  assert set(J)==inc and len(inc)==5
  m=(s(i-1)==si)+2*(s(i+1)==si)
  R=tuple(G[j] for j in J)
  w=rowmode(m,R)
  if not w:return (),15
  tabs.append((J,w))
 for i,j in combinations(range(15),2):
  w=pairmode(G[i],G[j],(B[j]-B[i])%15)
  if not w:return (),120
  tabs.append(((i,j),w))
 return tuple(tabs),0
def propagate(D,T):
 while True:
  Q=list(D);ret=[]
  for J,src in T:
   active=[];m=[0]*len(J)
   for w in src:
    if any(not (D[j]&x) for j,x in zip(J,w)):continue
    active.append(w)
    for k,x in enumerate(w):m[k]|=x
   if not active:return None
   for j,x in zip(J,m):Q[j]&=x
   if len(active)>1:ret.append((J,active))
  if not all(Q):return None
  if tuple(Q)==D:return D,tuple(ret)
  D=tuple(Q);T=tuple(ret)
def test(G,T,mark,limit):
 D=tuple((Z if i==mark else DOM[r]&NON12) for i,r in enumerate(G))
 assert all(D)
 count=nodes=0;first=None
 rs=propagate(D,T)
 if rs is None:return 'propagation',0,0,0,-1
 cap=1
 for d in rs[0]:cap*=d.bit_count()
 def visit(Q,tab):
  nonlocal count,nodes,first
  nodes+=1
  if count>=limit:return
  u=propagate(Q,tab)
  if u is None:return
  Q,tab=u
  values=[(q.bit_count(),i) for i,q in enumerate(Q) if q.bit_count()>1]
  if not values:
   count+=1
   if first is None:first=Q
   return
  _,i=min(values)
  for b in bits(Q[i]):
   visit(Q[:i]+(b,)+Q[i+1:],tab)
   if count>=limit:return
 visit(*rs)
 return ('survives' if count else 'searched'),nodes,count,cap,first
if __name__=='__main__':
 shard,mod=map(int,sys.argv[1:3]);limit=int(sys.argv[3]) if len(sys.argv)>3 else 1
 R=Counter();known=Counter()
 for k,l in enumerate(Path('breaks.txt').read_text().splitlines()):
  if k%mod!=shard:continue
  G=tuple(map(int,l));h=G.count(6)
  if h>1:continue
  T,reason=setup(G)
  for mark,r in enumerate(G):
   if h and r!=6:continue
   z,n,c,u,first=(f'setup{reason}',0,0,0,-1) if reason else test(G,T,mark,limit)
   label=''.join('5679XYZ'[a.bit_length()-1] for a in first) if isinstance(first,tuple) else '-'
   print(k,l,mark,r,z,n,c,u,label,flush=True)
   R[z]+=1;known[r,z]+=1
 print(R,sorted(known.items()),file=sys.stderr,flush=True)
