"""Independent tags-first packet and least-block exact verification with full STS(9) census."""
import json
from collections import Counter,defaultdict
from itertools import combinations, permutations, product
ALL=(1<<9)-1
def bits(s):
 while s:
  b=s&-s;s^=b;yield b.bit_length()-1
def enc(s):return sum(1<<x for x in s)
def exact(U,rows):
 I=defaultdict(list)
 for m,data in rows:
  for b in bits(m): I[b].append((m,data))
 def rec(X):
  if not X:
   yield ();return
  b=next(bits(X))
  for m,data in I[b]:
   if m&X!=m:continue
   for q in rec(X^m):yield (data,*q)
 return rec(U)

def all9():
 P={p:i for i,p in enumerate(combinations(range(9),2))}
 C=[(enc(P[p]for p in combinations(q,2)),enc(q))for q in combinations(range(9),3)]
 T={tuple(sorted(T))for T in exact((1<<36)-1,C)}
 assert len(T)==840
 I={}
 for F in sorted(T):
  R=tuple(sorted({tuple(sorted(q))for q in combinations(F,3)if q[0]|q[1]|q[2]==511 and sum(q)==511}))
  assert len(R)==4 and len(set(sum(R,())))==12
  for i,b in enumerate(R):
   K=tuple(x for x in F if x not in b)
   assert K not in I
   I[K]=(F,R,i)
 return T,I

def packet_data(path):
 W=json.load(open(path))
 T=sorted(tuple(t)for B in W['parallel']for t in B); idx={t:i for i,t in enumerate(T)}
 assert len(T)==117
 assert Counter(z for t in T for z in combinations(t,2))==Counter(combinations(range(27),2))
 RR=[[idx[tuple(t)]for t in B]for B in W['orthogonal'][0]]
 M=sorted(sum(RR,[])); assert len(M)==81
 assert len(set(M))==81 and all([x//9 for x in T[b]]==[0,1,2] for b in M)
 sides={b:tuple(1<<(x%9)for x in T[b])for b in M}
 def go(groups,p,q,r,V):
  if not groups:
   yield tuple(sorted(V)),(511^p,511^q,511^r);return
  for b in groups[0]:
   a,c,e=sides[b]
   if a&p or c&q or e&r:continue
   yield from go(groups[1:],p|a,q|c,r|e,(*V,b))
 C=sorted(q for G in combinations(RR,6)for q in go(G,0,0,0,()))
 assert len(C)==len(set(C))
 rows=sorted({Q for Q,S in go(RR,0,0,0,())})
 assert rows
 R=sorted({tuple(sorted(U))for U in exact(enc(M),[(enc(C),C)for C in rows])})
 assert R
 return T,RR,R,C

def projective_chart(masks):
 V=[p for p in product(range(3),repeat=3) if next((v for v in p if v),0)==1]
 def incid(p,n):return not(sum(a*b for a,b in zip(p,n))%3)
 def sigs(X):return tuple(sorted(tuple(i for i in range(len(X))if p in X[i]) for p in range(13)))
 target=sigs([set(bits(m)) for m in masks])
 L=[{i for i,p in enumerate(V)if incid(p,n)}for n in V]
 for ids in permutations(range(13),len(masks)):
  if sigs([L[j]for j in ids])!=target:continue
  norm=[V[j]for j in ids]
  labels=[None]*13
  for sig in set(target):
   rr=[c for c in range(13)if tuple(i for i,m in enumerate(masks)if m>>c&1)==sig]
   P=[p for p in V if tuple(i for i,n in enumerate(norm)if incid(p,n))==sig]
   assert len(rr)==len(P)
   for u,p in zip(rr,P):labels[u]=p
  return labels,norm
 return None

def output_witness(T,RR,R,tt,p,s,m,classes):
 d=[list(range(4)),p,s]
 internal=[[]for _ in range(4)]
 for g in range(3):
  W=sorted(tuple(sorted(q))for q in combinations(tt[g],3)if q[0]|q[1]|q[2]==511 and sum(q)==511)
  assert len(W)==4
  for i,D in enumerate(W):
   internal[d[g][i]] += [tuple(g*9+x for x in bits(t))for t in D]
 def tr(i):
  if i<117:return T[i]
  g,x=divmod(i-117,512)
  return tuple(g*9+v for v in bits(x))
 base=internal+[[T[i]for i in row]for row in R]
 X=[[T[b]for b in row]for row in RR]
 Y=[[tr(b)for b in row]for row in classes]
 labels,normals=projective_chart((15,m))
 return dict(T=tt,parallel=base,labels=labels,lines=normals,orthogonal=[X,Y])

def run(path):
 T9,S=all9()
 T,RR,BR,pack=packet_data(path)
 keep=tuple(tuple(sorted(enc(x%9 for x in t) for t in [q for q in T if all(x//9==k for x in q)]))for k in range(3))
 crossMask=[sum(1<<(9*a+b)for a,b in combinations(bits(t),2)) if t.bit_count()==3 else 0 for t in range(512)]
 maps=list(permutations(range(4)))
 allstat=Counter(); sys=defaultdict(Counter); exactsystem=set(); witnesses={}; triples=Counter()
 for bi,R in enumerate(BR):
  col={b:i for i,C in enumerate(R)for b in C}
  rows=defaultdict(list)
  for V,Q in pack:
   g={col[b]for b in V}
   if len(g)==6:rows[enc(g)].append((enc(V),Q,tuple(crossMask[x]for x in Q),V))
  allR=defaultdict(lambda:defaultdict(set))
  for M,Y in rows.items():
   U=enc(b for i in bits(M)for b in R[i])
   I=defaultdict(list)
   for z in Y:
    for b in z[3]:I[b].append(z)
   if any(not I[b]for b in bits(U)):continue
   def go(A,P):
    if not A:
     yield ();return
    for z in I[next(bits(A))]:
     if z[0]&A!=z[0] or any(a&b for a,b in zip(P,z[2])):continue
     for tail in go(A^z[0],tuple(a|b for a,b in zip(P,z[2]))):yield (z,*tail)
   for P in go(U,(0,0,0)):
    allstat['covers']+=1
    D=[[z[1][g]for z in P]for g in range(3)]
    q=[S.get(tuple(sorted(a)))for a in D]
    if any(x is None for x in q):continue
    allstat['structural']+=1
    TT,PP,KK=zip(*q); exactsystem.add(TT)
    ki=[{t:i for i,pc in enumerate(Q)for t in pc}for Q in PP]
    for p,s in product(maps,repeat=2):
     if p[KK[1]]!=KK[0] or s[KK[2]]!=KK[0]:continue
     if not all(len({ki[0][z[1][0]],p[ki[1][z[1][1]]],s[ki[2][z[1][2]]]})==3 for z in P):continue
     mask=(1<<KK[0])|((511^M)<<4)
     res=tuple(sorted(tuple(sorted([*z[3],*(117+512*g+t for g,t in enumerate(z[1]))]))for z in P))
     allR[TT,p,s][mask].add(res)
     allstat['aligned']+=1
  for (tt,p,s),D in allR.items():
   S0=sys[tt];S0['bases']+=1;V=[]
   for m,rows0 in sorted(D.items()):
    V.append((m,[tuple(map(set,y))for y in sorted(rows0)]));S0['lines']+=len(rows0)
    if path=='THREE-WITNESS.json' and tt not in witnesses:
     witnesses[tt]=output_witness(T,RR,R,tt,p,s,m,min(rows0))
   def equal(a,b):return all(len(x&y)<2 for x in a for y in b)
   for (m,X),(n,Y) in combinations(V,2):
    if (m&n).bit_count()!=1:continue
    for x,y in product(X,Y):
     if not equal(x,y):continue
     assert projective_chart((15,m,n)) is not None
     S0['triples']+=1
     triples['concurrent' if 15&m&n else 'triangle']+=1
     for o,Z in V:
      if o<=n or (o&m).bit_count()!=1 or (o&n).bit_count()!=1:continue
      for z in Z:
       assert not (equal(x,z) and equal(y,z)),'FOUR even without projective embeddability'
 print('840 exact labelled STS(9), 3360 distinct 9-triple complements,',len(pack),'independent packets,',len(BR),'cross base KTS covers')
 print('independent totals',dict(allstat),'live STS',len(sys),'pre-alignment STS choices',len(exactsystem))
 bychange=defaultdict(Counter)
 for tt,cs in sorted(sys.items()):
  changes=sum(a!=b for a,b in zip(tt,keep))
  bychange[changes]['systems']+=1
  bychange[changes].update(cs)
  if path=='THREE-WITNESS.json' or cs['triples']:print('system',tt,'changed fibres',changes,'counts',dict(cs))
 print('by number of changed fibres',[(c,dict(cs))for c,cs in sorted(bychange.items())])
 print('true triple projective shapes',dict(triples))
 name='ROOT0' if path=='THREE-WITNESS.json' else path.removesuffix('.json')
 with open(name+'-SYSTEMS.json','w') as f:json.dump([dict(internal=tt,**dict(cs))for tt,cs in sorted(sys.items())],f,separators=(',',':'))
 if path=='THREE-WITNESS.json':
  assert len(BR)==8 and len(pack)==35865
  assert allstat=={'covers':493,'structural':355,'aligned':284}
  assert len(sys)==3 and sys[keep]=={'bases':23,'lines':172,'triples':12}
  assert sorted(sum(a!=b for a,b in zip(tt,keep))for tt in sys)==[0,3,3]
  assert sum(c['triples']for c in sys.values())==12
  assert sum(c['bases']for c in sys.values())==50
  assert sum(c['lines']for c in sys.values())==284
  with open('WITNESSES.json','w') as f:json.dump([witnesses[tt] for tt in sorted(witnesses)],f,separators=(',',':'))
if __name__=='__main__':
 import sys
 run(sys.argv[1] if len(sys.argv)>1 else 'THREE-WITNESS.json')
