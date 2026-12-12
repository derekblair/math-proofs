"""Cross packets for the public fixture, retained auxiliary 0, one altered fibre."""
from itertools import combinations,product
from collections import defaultdict
from signature import *
from search import chart,GOOD,compatible
PLOTS=(1<<9)-1

def data(path,k):
 W,T,A,B=read(path)
 assert len(A)>=1
 F=Fixed(T,[A[0]])
 C=F.sigs[(0,)]
 G=F.classes(C); covers=list(F.split(C,G))
 assert covers and G
 assert all(sorted(x//9 for x in T[i])==[0,1,2] for i in C)
 assert all(len({x//9 for x in T[i]})==1 for i in F.sigs[()])
 fixed=[i for i in range(3)if i!=k]
 dirs={}
 for g in fixed+[k]:
  c=sorted([i for i in F.sigs[()]if T[i][0]//9==g])
  D=[]
  for row in B:
   v=tuple(sorted(sum(bit(x%9) for x in T[i])for i in row if i in c))
   if v:D.append(v)
  assert len(D)==4 and all(len(r)==3 for r in D)
  dirs[g]=D
 return W,T,A,B,F,C,covers,fixed,dirs

def make_packets(T,F,C,k,fixed,dirs):
 j,h=fixed; a=[(sum(bit(x%9) for x in T[b] if x//9==g),b)for b in C for g in (j,h)]
 trip={b:[sum(bit(x%9) for x in T[b] if x//9==g) for g in range(3)] for b in C}
 ini=[]; counts=0
 def walk(allowed,q0,q1,q2,used,i,pts):
  nonlocal counts
  counts+=1
  if q1==0:
   assert q2==0 and len(pts)==6
   ini.append((tuple(sorted(pts)),PLOTS^q0,used1,used2))
   return
  # choose an uncovered point of one unchanged fibre
  left=[[b for b in allowed if trip[b][g]&bit(p)] for g,mask in ((j,q1),(h,q2)) for p in lowbits(mask)]
  opt=min(left,key=len)
  for b in opt:
   p=trip[b]; mark=bit(F.tags[b][0])
   A=[c for c in allowed if all(not (trip[c][g]&p[g])for g in range(3)) and not (mark&bit(F.tags[c][0]))]
   walk(A,q0|p[k],q1^p[j],q2^p[h],used|mark,i+1,(*pts,b))
 for used1,used2 in product(sum(dirs[j],()),sum(dirs[h],())):
  mask1,mask2=PLOTS^used1,PLOTS^used2
  avail=[b for b in C if not (trip[b][j]&used1 or trip[b][h]&used2)]
  walk(avail,0,mask1,mask2,0,0,())
 assert len(set(ini))==len(ini)
 return ini,counts

def altered(left):
 if len(set(left))!=9:return None
 if any(sum(bool(x&bit(p))for x in left)!=3 for p in range(9)):return None
 pairs=Counter(edge for x in left for edge in combinations(lowbits(x),2))
 if len(pairs)!=27 or any(x!=1 for x in pairs.values()):return None
 E=set(combinations(range(9),2))-set(pairs)
 rem=[]
 while E:
  a,b=min(E);N={x for x in range(9)if tuple(sorted((a,x))) in E}
  if len(N)!=2:return None
  c,=N-{b}
  if tuple(sorted((b,c))) not in E:return None
  h=tuple(sorted((a,b,c)));E.difference_update(combinations(h,2))
  rem.append(sum(bit(x) for x in h))
 if len(rem)!=3 or sum(rem)!=511:return None
 T=tuple(sorted((*left,*rem)))
 R=sorted({tuple(sorted((a,b,c)))for a,b,c in combinations(T,3)if a|b|c==511})
 if len(R)!=4 or set(sum((list(x)for x in R),[]))!=set(T):raise ValueError((T,R))
 return T,tuple(R),R.index(tuple(sorted(rem)))

def covers_for(T,F,C,R,I,jq,hq,k,fixed,dirs):
 # Input rows have pre-indexed unchanged-fibre triples; require full cross and fixed-internal coverage.
 t0={(g,x):117+i for i,(g,x) in enumerate((g,x)for g in fixed for y in dirs[g]for x in y)}
 j,h=fixed
 rows=defaultdict(list)
 owner={x:i for i,Y in enumerate(R) for x in Y}
 for z in I:
  row,a,b,c=z
  roles=sum(bit(x)for x in {owner[x]for x in row})
  if roles.bit_count()!=6:continue
  rows[roles].append((sum(bit(x)for x in row),a,b,c,row))
 allstat=Counter()
 for roles,rows0 in rows.items():
  needC=sum(bit(x)for i,Y in enumerate(R) if roles>>i&1 for x in Y)
  for jb,hb in product(range(4),repeat=2):
   need1={x for i,Y in enumerate(dirs[j])if i!=jb for x in Y}
   need2={x for i,Y in enumerate(dirs[h])if i!=hb for x in Y}
   RR=[(B|bit(t0[j,b])|bit(t0[h,c]),a,b,c,row) for B,a,b,c,row in rows0 if b in need1 and c in need2]
   need=needC|sum(bit(t0[j,x])for x in need1)|sum(bit(t0[h,x])for x in need2)
   if len(RR)<9:continue
   idx={i:[]for i in lowbits(need)}
   for z in RR:
    for i in lowbits(z[0]):idx[i].append(z)
   if any(not x for x in idx.values()):continue
   allstat['live_exacts']+=1
   def matches(U,used,A):
    allstat['nodes']+=1
    if not U:
     allstat['covers']+=1
     data=altered([a for _,a,b,c,row in A])
     if data is not None:
      allstat['valid_altered']+=1
      yield roles,jb,hb,data,A
     return
    o=min(([p for p in idx[i] if p[0]&U==p[0] and not used&p[5]]for i in lowbits(U)),key=len)
    for z in o:yield from matches(U^z[0],used|z[5],(*A,z[:5]))
   # Missing-fibre pair uniqueness can be filtered on the fly.
   RR2=[(*z,sum(bit(9*u+v)for u,v in combinations(lowbits(z[1]),2)))for z in RR]
   idx={i:[]for i in lowbits(need)}
   for z in RR2:
    for i in lowbits(z[0]):idx[i].append(z)
   yield from matches(need,0,())
 yield allstat

def permfix(a,b):
 from itertools import permutations
 return [q for q in permutations(range(4))if q[a]==b]
def compat_bits(R):
 ids={i for q in R for i in q}
 return {tuple(sorted((a,b)))for q in R for a,b in combinations(q,2)}
def inds(m):return set(lowbits(m))
def scan(path,k=0):
 W,T,A,B,F,C,BR,fixed,dirs=data(path,k)
 j,h=fixed
 I,n=make_packets(T,F,C,k,fixed,dirs)
 print('altered fibre',k,'packets',len(I),'walk nodes',n,flush=True)
 J={x:i for i,Y in enumerate(dirs[j])for x in Y}
 H={x:i for i,Y in enumerate(dirs[h])for x in Y}
 seen=set(); pairs=0; triples=0; found=0; keys=0; line_tot=0; S=Counter()
 for bi,R in enumerate(BR):
  buckets=defaultdict(lambda:defaultdict(dict))
  S0=Counter()
  for raw in covers_for(T,F,C,R,I,None,None,k,fixed,dirs):
   if isinstance(raw,Counter):
    S0+=raw;break
   roles,jb,hb,(TT,KR,kb),A0=raw
   K={x:i for i,Y in enumerate(KR)for x in Y}
   for vh,vk in product(permfix(hb,jb),permfix(kb,jb)):
    if any(len({vk[K[a]],J[b],vh[H[c]]})!=3 for _,a,b,c,Q in A0):continue
    m=bit(jb)|((511^roles)<<4)
    rows=tuple(sorted(tuple(sorted((*Q,117+512*k+a,117+512*j+b,117+512*h+c))) for _,a,b,c,Q in A0))
    buckets[TT,vh,vk][m][rows]=None
    S0['aligned']+=1;seen.add(TT)
  S+=S0
  for (TT,vh,vk),vv in buckets.items():
   keys+=1
   live=[]
   for m,A0 in sorted(vv.items()):
    line_tot+=len(A0)
    live.append((m,[(R,compat_bits(R))for R in A0]))
   for (a,KA),(b,KB) in combinations(live,2):
    if (a&b).bit_count()!=1:continue
    for RA,EA in KA:
     for RB,EB in KB:
      if EA&EB:continue
      pairs+=1
      U=EA|EB
      for c,KC in live:
       if c<=b or (a&c).bit_count()!=1 or (b&c).bit_count()!=1 or chart([inds(q)for q in (15,a,b,c)]) not in GOOD:continue
       for RC,EC in KC:
        if not U&EC:
         print('FOUND FOUR',k,bi,m,a,b,c,TT,vh,vk,R,RA,RB,RC,flush=True)
         return True
  print('cross base',bi,'stats',dict(S0),'buckets',len(buckets),flush=True)
 print('TOTAL',k,'stats',dict(S),'variant systems with at least a second line',len(seen),
       'bases with any second line',keys,'additional line resolutions',line_tot,
       'compatible pairs of added lines',pairs,'no four',True,flush=True)
 return False

if __name__=='__main__':
 import argparse
 q=argparse.ArgumentParser();q.add_argument('--fibre',type=int,choices=(0,1,2));q.add_argument('path',nargs='?',default='THREE-WITNESS.json')
 a=q.parse_args()
 for k in range(3)if a.fibre is None else [a.fibre]:scan(a.path,k)
