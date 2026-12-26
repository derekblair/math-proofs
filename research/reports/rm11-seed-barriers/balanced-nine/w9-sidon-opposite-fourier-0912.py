#!/usr/bin/env python3
import itertools,json,random,sys
from collections import Counter
A=[0,1,2,4,8,16,32,64,57,86,115,124]
pc=int.bit_count
chars=[[1-2*(pc(x&d)%2) for d in range(128)] for x in range(128)]
a=[sum(chars[d][x]<0 for x in A) for d in range(128)]
mons=list(itertools.combinations_with_replacement(range(7),2))
C=[sum(((d>>i&1)&(d>>j&1))<<k for k,(i,j) in enumerate(mons)) for d in range(128)]
subsets=list(itertools.chain(itertools.combinations(range(9),2),itertools.combinations(range(9),4)))
half=[[d for d in range(128) if chars[z][d] == 1] for z in range(1,128)]
def xor(xs):
 r=0
 for x in xs:r^=x
 return r
def row_insert(rows,m,b):
 while m:
  k=m.bit_length()-1
  if k not in rows:rows[k]=(m,b);return True
  r,h=rows[k];m^=r;b^=h
 return not b

def coeff_solutions(rows):
 piv=sum(1<<i for i in rows)
 free=((1<<28)-1)^piv
 s=free
 while True:
  c=s
  for i in sorted(rows):
   m,b=rows[i]
   c|=((pc(m&c)%2)^b)<<i
  yield c
  if not s:break
  s=(s-1)&free

def hadamard(V):
 V=list(V)
 for size in (1,2,4,8,16,32,64):
  for j in range(0,128,2*size):
   for k in range(j,j+size):
    x,y=V[k],V[k+size]
    V[k],V[k+size]=x+y,x-y
 return V

def basic(dom):
 # For each inverse-Walsh coefficient, center its interval at the
 # sum of midpoints, and use the same radius for every choice of signs.
 low=[ws[0] for ws in dom]; hi=[ws[-1] for ws in dom]
 radius=sum(h-l for l,h in zip(low,hi))
 middle=hadamard([l+h for l,h in zip(low,hi)])
 residue=hadamard(low)
 def targets(m,r,g,t):
  return any(abs(u-m)<=r and not (u//2-g)%8 for u in t)
 if not all(targets(m,radius,g,(0,256)) for m,g in zip(middle,residue)):
  return 'inverse'
 # Full Parseval and pair-correlation halfspaces.
 el=[min(w*w for w in ws) for ws in dom]
 eh=[max(w*w for w in ws) for ws in dom]
 if not sum(el)<=128*19<=sum(eh):return 'energy'
 for H in half:
  l1=sum(el[d] for d in H);h1=sum(eh[d] for d in H)
  l2=sum(el)-l1;h2=sum(eh)-h1
  lo=max(l1,128*19-h2,64*19)
  high=min(h1,128*19-l2,64*37)
  if lo+(64*19-lo)%128>high:return 'pair'
 # Inverse Walsh on each annihilator of a nonzero translation.
 # It returns an integer multiple of 64 with multiplier 0,1,2.
 for z in range(1,128):
  rr=sum(hi[d]-low[d] for d in half[z-1])
  for x in range(128):
   if x>(x^z):continue
   m=(middle[x]+middle[x^z])//2
   g=(residue[x]+residue[x^z])//2
   if not targets(m,rr,g,(0,128,256)):return 'coset'
 return 'retained'

def domains(r):
 P=r['projected']
 labels=[u for u in range(512) if all(pc(u&m)%2==q for m,q in r['rows'])]
 assert len(labels)==2 and labels[0]^labels[1]==511
 u=labels[0]
 L=[0]*128
 for s in subsets:
  d=xor(P[i] for i in s)
  L[d]|=1<<(sum(u>>i&1 for i in s)%2)
 D=[(0,)]; R={}
 for d in range(1,128):
  B=tuple(b for b in range(0,20,2) if all(
      (s:=min(w,31-w))>=12 and (s!=12 or L[d]>>h&1)
      for h,w in enumerate((a[d]+b,a[d]+19-b))))
  assert B
  qs={b//2%2 for b in B}
  if len(qs)==1:assert row_insert(R,C[d],qs.pop())
  D.append(B)
 return D,R

def check():
 rand=random.Random(7093424)
 for _ in range(30):
  B=rand.sample(range(128),19);g=xor(B);B=[x^g for x in B]
  W=[sum(chars[d][x] for x in B) for d in range(128)]
  assert all(w%4==3 for w in W)
  assert hadamard(W)==[128*(x in B) for x in range(128)]
  for z,H in enumerate(half,1):
   v=sum(W[d]**2 for d in H)
   assert v==64*(19+sum((x^z) in B for x in B))
   I=hadamard([W[d] if d in H else 0 for d in range(128)])
   assert I==[64*((x in B)+((x^z) in B)) for x in range(128)]
  # Random nontrivial superdomains on the same residue class.
  dom=[sorted(set([w]+[w+rand.choice((-16,-8,8,16)) for _ in range(rand.randrange(4))])) for w in W]
  assert basic(dom)=='retained'
 print('constructive controls',30, 'cover every inverse row and annihilator')
check()
stats=Counter()
surv=[]
for line in open(sys.argv[1]):
 r=json.loads(line);D,R=domains(r);left=[]
 for q in coeff_solutions(R):
  dom=[(19,)]+[tuple(19-2*b for b in reversed(D[d]) if b//2%2==pc(C[d]&q)%2) for d in range(1,128)]
  assert all(dom)
  tag=basic(dom);stats[tag]+=1
  if tag=='retained':left.append(q)
 if left:surv.append({**r,"quad":left})
print('quadratic assignments',sum(stats.values()),dict(stats),'projected retained',len(surv))
with open(sys.argv[2],'w') as f:
 for s in surv:print(json.dumps(s,separators=(',',':')),file=f)

