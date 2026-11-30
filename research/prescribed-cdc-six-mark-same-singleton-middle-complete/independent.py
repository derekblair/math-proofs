from collections import defaultdict
from hashlib import sha256
from itertools import permutations,product
from pathlib import Path
import sys
C=(1,2,3)
hue={ c:{i:j for i,j in zip((0,1,2,3),(0,c,*[d for d in C if d!=c]))} for c in C}
masks=(0,2,4,6)
def toggle(stem,load):
 return tuple(hue[stem][x] for x in load)
def moves(i):
 return [(j,i^j) for j in C if i!=j]
def encoding(R,M):
 return ''.join(f'{y+4*z:x}{b}' for y,z,b in sorted(R,key=lambda t:(t[0]+4*t[1],t[2]))), ''.join(map(str,M))

def physical(t,s):
 if isinstance(t,int):
  yield (s,0) if t==1 else (0,s);return
 for a,b in moves(s):
  for (u,v),(x,y) in product(physical(t[0],a),physical(t[1],b)):
   yield u^x,v^y
def pinned(t,sides,parent):
 if isinstance(t,int):return int(sides>>(t-1)&1!=parent)
 return min((root!=parent)+pinned(t[0],sides,root)+pinned(t[1],sides,root) for root in range(2))

trees=(1,((1,2),(1,2)),(2,((1,2),(1,2))),(1,((1,2),(1,2))),((1,2),((1,2),(1,2))),((2,(1,2)),((1,2),(1,2))),((1,(1,2)),((1,2),(1,2))),(((1,2),(1,2)),((1,2),(1,2))),(2,(1,2)),2,(1,(1,2)),(1,2))
def word(ids):
 t=[trees[i] for i in ids];R=set();D=[]
 for hs in product(C,repeat=len(t)):
  hs=(1,)+hs
  if any(a==b for a,b in zip(hs,hs[1:])):continue
  vals=[set(physical(a,b^c))for a,b,c in zip(t,hs,hs[1:])]
  for choice in product(*vals):
   u=v=0
   for a,b in choice:u^=a;v^=b
   R.add((u,v,hs[-1]))
 for sides in range(4):
  for L,H in product(range(2),repeat=2):
   best=2
   for bits in product(range(2),repeat=len(t)):
    path=(L,)+bits+(H,)
    d=sum(a!=b for a,b in zip(path,path[1:]))+sum(pinned(a,sides,b)for a,b in zip(t,bits))
    best=min(best,d)
   D.append(best)
 return R, D

def antiperiod(F):
 for i,j in ((0,1),(0,2),(1,2)):
  for c in (1,2):
   if any(tuple(t^(c if k in (i,j) else 0) for k,t in enumerate(w)) not in F for w in F):break
  else:return False
 return True

def actual(F,C0):
 R=set()
 for a,_ in moves(1):
  for b,r in moves(a):
   for q,rX in moves(b):
    for x,y,z in (toggle(r,w) for w in F):
     if x==(1^a^rX): R.add((y,z,q))
 D=[]
 for mask in masks:
  for L,H in product(range(2),repeat=2):
   best=2
   for x in range(2):
    S=mask|x
    for v in range(8):
     p0=v&1;p1=v>>1&1;p2=v>>2&1
     tup=(L,p0,p1,p2,H)
     g=sum(a!=b for a,b in zip(tup,tup[1:]))+(x!=p0)+(x!=p2)+C0[S if not p1 else 15-S]
     best=min(best,g)
   D.append(best)
 return encoding(R,D), R, D

data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=='92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7'
raw={}
for line in data.decode().splitlines():
 hexprof,cs=line.split();C0=tuple(map(int,cs))
 support=[j for j in range(4) if C0[1<<j]]
 if len(support)!=3:continue
 total=int(hexprof,16)
 old=[]
 while total:
  n=(total&-total).bit_length()-1;total&=total-1
  a,b,c=(n>>k&3 for k in (0,2,4))
  old.append((a,b,c,1^a^b^c))
 for indices in permutations(support):
  p=indices+(next(j for j in range(4) if j not in support),)
  F=frozenset(tuple(w[i] for i in p[:3])for w in old)
  D=tuple(C0[sum((c>>j&1)<<p[j] for j in range(4))]for c in range(16))
  if D[1]<2 or not antiperiod(F):continue
  raw[F,D]=actual(F,D)
assert len(raw)==75
classes={tag:(F,M) for tag,F,M in raw.values()}
assert len(classes)==16
log=[s.split() for s in Path('WITNESSES.txt').read_text().splitlines()]
verified=set()
assert sum(row[0]=="GATE" for row in log)==8
for kind,s,t,ids,indices in log:
 tag=(s,t);R,D=classes[tag]
 V,E=word(tuple(map(int,ids.split(','))))
 assert V<=R
 expect=tuple(i for i,(d,e) in enumerate(zip(D,E)) if e<d)
 if kind=='DOM':
  assert indices=='-' and not expect;verified.add(tag)
 else:
  assert expect==tuple(map(int,indices.split(','))) and all(E[i]==1 and D[i]==2 for i in expect)
assert len(verified)==12
print('75 exact raw profiles: 16 transfer-cut types, 12 dominant literal relays and 8 cut-one gates checked')
