from itertools import combinations
from collections import Counter
from functools import lru_cache
import contextlib,io,runpy,sys
with contextlib.redirect_stdout(io.StringIO()):
 g=runpy.run_path('sizing.py')
bits,odds,even_shift,parity,nb=(g[n] for n in ['bits','odds','even_shift','parity','neighbors'])
PAIRS=list(combinations(range(7),2))
faces={}; pairmasks=[]
for i,j in PAIRS:
 mask=0
 for a in range(128):
  if a>>i&1 or a>>j&1:continue
  q=1<<sum(x.bit_count() for x in pairmasks)
  if mask:q=1<<mask.bit_length()
  mask|=q
  for u,k in [(a,i),(a,j),(a^(1<<i),j),(a^(1<<j),i)]:
   v=u^(1<<k)
   e=(min(u,v),max(u,v));faces[e]=faces.get(e,0)^q
 pairmasks.append(mask)
assert len(faces)==448 and all(x.bit_count()==6 for x in faces.values())

def comp(n,k):
 if k==1:yield(n,);return
 for x in range(n+1):
  for tail in comp(n-x,k-1):yield (x,)+tail
weights=list(comp(5,7));assert len(weights)==462

def degree_cap(res,base,n,zset,u):
 remaining=list(res); fours=[int(n[i]==4) for i in range(7)]
 cap={}
 for (i,j),b in zip(PAIRS,base):
  iss=i in zset or j in zset
  if iss and b>4:return False
  if iss and b==4:
   if i in zset:fours[i]+=1
   if j in zset:fours[j]+=1
  cap[i,j]=min(u,(4-b)//2) if iss else u
 if any(fours[i]>1 for i in zset):return False
 future=[set(range(i+1,7)) for i in range(7)]
 def go(i):
  if i==7:return True
  if remaining[i]>sum(min(remaining[j],cap[i,j]) for j in future[i]):return False
  def fill(j,left):
   if j==7:
    return left==0 and go(i+1)
   b=base[PAIRS.index((i,j))]
   for t in range(min(left,remaining[j],cap[i,j])+1):
    quad=(t>0 and b+2*t==4)
    if quad and any(fours[h] for h in (i,j) if h in zset):continue
    remaining[j]-=t
    if quad:
     for h in (i,j):
      if h in zset:fours[h]+=1
    ok=fill(j+1,left-t)
    if quad:
     for h in (i,j):
      if h in zset:fours[h]-=1
    remaining[j]+=t
    if ok:return True
   return False
  return fill(i+1,remaining[i])
 return go(0)

def qs(C):
 D=0;n=[0]*7
 for a,b in C:
  D^=faces[a,b];n[(a^b).bit_length()-1]+=1
 if max(n)>4 or n.count(4)>1:return 'multiplicity',None
 u=(32-D.bit_count())//2
 if D.bit_count()%2 or u<0:return 'coface',None
 base=[(D&P).bit_count() for P in pairmasks]
 b=n[:]
 for (i,j),v in zip(PAIRS,base):b[i]+=v;b[j]+=v
 if any(t%2==0 for t in b):return 'axis parity',None
 q=[(v-9)//2 for v in b];L=[max(0,-v) for v in q]
 assert sum(q)==5-2*u
 if max(L)>u or sum(L)>2*u:return 'axis count',None
 zero={i for i in range(7) if b[i]<=9 and all(v<=4 for (j,k),v in zip(PAIRS,base) if i in (j,k)) and int(n[i]==4)+sum(v==4 for (j,k),v in zip(PAIRS,base) if i in (j,k))<=1}
 if len(zero)<2:return 'axes candidate',None
 types=Counter()
 for w in weights:
  zz={i for i,x in enumerate(w) if x==0}
  if not zz<=zero:continue
  res=[t-v for t,v in zip(w,q)]
  if min(res)<0 or max(res)>u:continue
  if degree_cap(res,base,n,zz,u):
   types[tuple(sorted(w,reverse=True))]+=1
 return ('survives',types) if types else ('coupled pair',None)

def match(A,Z):
 if not A:
  yield ();return
 u=min(A)
 for v in sorted(Z):
  if (u^v).bit_count()==1:
   for tail in match(A-{u},Z-{v}):yield ((min(u,v),max(u,v)),)+tail

def run(i):
 row=list(map(int,list(open('markers.in'))[i].split()))
 x0,x1,x2,a,k,l,*v=row; P=sorted(set(v[:l])^set(v[l+1:])); A=sum(1<<x for x in P)
 d=x0^x1^x2^a; dims=[j for j in range(8) if j!=k]
 target=tuple(((d>>j)^(d>>k))&1 for j in dims); assert sum(target)>=5
 Bset={w^A for w in (odds if v[l]%2 else even_shift(P)) if (w^A).bit_count()==14}
 T=Counter();types=Counter();seen=set();witness=[]
 for B in sorted(Bset):
  S=B&parity[0]; Z=B&parity[1]
  if S.bit_count()==9:S,Z=Z,S
  if S.bit_count()!=5:continue
  for u in bits(S):
   for N in combinations(bits(nb[u]&Z),5):
    Starr=tuple((min(u,t),max(u,t)) for t in N)
    for more in match(set(bits(S))-{u},set(bits(Z))-set(N)):
     C=tuple(sorted(Starr+more));assert len(set(C))==9 and C not in seen;seen.add(C)
     D=Counter();N0=[0]*7
     for a,b in C:D[a]+=1;D[b]+=1;N0[(a^b).bit_length()-1]^=1
     assert sum(1<<x for x,j in D.items() if j%2)==B
     T['literal matches']+=1
     if N0!=list(target):continue
     T['parity passes']+=1
     k,q=qs(C);T[k]+=1
     if q:types.update(q);witness.append((C,q))
 print(i,'B14',len(Bset),'totals',dict(sorted(T.items())),'profile multiplicities',sorted(types.items()))
 return witness
if __name__=='__main__':
 for i in map(int,sys.argv[1:]):run(i)
