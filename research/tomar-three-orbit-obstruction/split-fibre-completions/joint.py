"""Exact joint variation in all three omitted STS9 fibres."""
from packets import *
from itertools import permutations
def full_packets(F,C):
 init=sum(bit(x)for x in C)
 pt=[tuple(bit(x%9)for x in t) for t in F.T]
 pairs={u:sum(bit(9*a+b)for a,b in combinations(lowbits(u),2))
        for u in range(512)if u.bit_count()==3}
 out=[];n=0
 def go(Q,d,cur,P0,P1,P2,mask):
  nonlocal n;n+=1
  if d==0:
   R=PLOTS^P0,PLOTS^P1,PLOTS^P2
   E=tuple(pairs[v]for v in R)
   out.append((cur,mask,R,E))
   return
  while Q.bit_count()>=d:
   b=next(lowbits(Q));Q^=bit(b)
   a,c,e=pt[b]
   go(Q&~F.same[b],d-1,(*cur,b),P0|a,P1|c,P2|e,mask|bit(b))
 go(init,6,(),0,0,0,0)
 return out,n

def joint_covers(R,I):
 owner={x:i for i,Y in enumerate(R) for x in Y}
 pool=defaultdict(list)
 for Q,mask,V,E in I:
  m=sum(bit(g)for g in {owner[x]for x in Q})
  if m.bit_count()==6:pool[m].append((Q,mask,V,E))
 stat=Counter()
 for m,H in pool.items():
  need=sum(bit(x)for j,C in enumerate(R)if m>>j&1 for x in C)
  L={i:[]for i in lowbits(need)}
  for z in H:
   for i in z[0]:L[i].append(z)
  if any(not w for w in L.values()):continue
  stat['nonempty']=stat['nonempty']+1
  def rec(A,P,Q0):
   stat['nodes']+=1
   if not A:
    stat['covers']+=1
    d=tuple(altered([z[2][g] for z in Q0])for g in range(3))
    if all(x is not None for x in d):
     stat['structural']+=1
     yield m,d,Q0
    return
   best=None
   for i in lowbits(A):
    G=[]
    for z in L[i]:
     if z[1]&A==z[1] and all(not (z[3][g]&P[g])for g in range(3)):
      G.append(z)
      if best is not None and len(G)>=len(best):break
    if best is None or len(G)<len(best):
     best=G
     if len(best)<=1:break
   for z in best:
    yield from rec(A^z[1],tuple(z[3][g]|P[g]for g in range(3)),(*Q0,z))
  yield from rec(need,(0,0,0),())
 yield stat

def run(path):
 W,T,A,B,F,C,BR,fixed,dirs=data(path,0)
 I,n=full_packets(F,C)
 print('packets all fibres',len(I),'point search nodes',n,flush=True)
 HH=set();max_state=0;pairs=0;allstats=Counter();all_line=0;all_bases=0
 for bi,R in enumerate(BR):
  buckets=defaultdict(lambda:defaultdict(set))
  stat=Counter()
  for item in joint_covers(R,I):
   if isinstance(item,Counter):
    stat+=item;break
   m,d,Q0=item
   TT,D,K=zip(*d)
   KK=[{x:i for i,Y in enumerate(Z)for x in Y}for Z in D]
   for p,q in product(permfix(K[1],K[0]),permfix(K[2],K[0])):
    if any(len({KK[0][a],p[KK[1][b]],q[KK[2][c]]})!=3 for _,_,(a,b,c),_ in Q0):continue
    omit=bit(K[0])|((511^m)<<4)
    cls=tuple(sorted(tuple(sorted((*row,*(117+512*g+w for g,w in enumerate(V))))) for row,_,V,_ in Q0))
    buckets[(TT,p,q)][omit].add(cls)
    HH.add(TT);stat['aligned']+=1
  for (TT,p,q),A0 in buckets.items():
   all_bases+=1
   V=[]
   for mask,S in sorted(A0.items()):
    all_line+=len(S)
    V.append((mask,[(L,compat_bits(L))for L in S]))
   for (m,M),(z,Z) in combinations(V,2):
    if (m&z).bit_count()!=1:continue
    for (a,P),(b,Q) in product(M,Z):
     if P&Q:continue
     pairs+=1
     U=P|Q
     for o,O in V:
      if o<=z or (o&m).bit_count()!=1 or (o&z).bit_count()!=1 or chart([inds(v)for v in (15,m,z,o)]) not in GOOD:continue
      for c,W0 in O:
       if not U&W0:
        print('FOUND FOUR',bi,m,z,o,TT,p,q,R,a,b,c,flush=True);return
  allstats+=stat
  print('cross base',bi,dict(stat),'live bases',len(buckets),'cumulative systems',len(HH),flush=True)
 print('TOTAL',dict(allstats),'live systems',len(HH),'live bases',all_bases,'new lines',all_line,'pairs',pairs)
 print('systems count',len(HH))
if __name__=='__main__':
 import sys
 run(sys.argv[1] if len(sys.argv)>1 else 'THREE-WITNESS.json')
