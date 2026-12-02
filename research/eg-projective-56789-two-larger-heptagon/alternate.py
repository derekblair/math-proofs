from geom import *
from alt_regions import rows
from math import comb
big=[(7,4),(8,3),(9,2),(9,3)]
def good(A,B,t):
 d,i=A; e,j=B
 return not target(d+e-2,i+j-t)
from pathlib import Path
counts=Counter()
def checkmask(T,E,G,F,forced,counts):
    A=sorted(set(range(len(G)))-F[0],key=lambda v:(-sum(v in F[z] for z in range(4)),v))
    need=[m-len(forced&F[z]) for z,(d,m) in enumerate(T)]
    mask=lambda xs:sum(1<<x for x in xs)
    bitset={ab:mask(F[ab[0]]&F[ab[1]]) for ab in E}
    CYC=cycles(G)
    fs=[tuple(z for z in range(4) if v in F[z]) for v in A]
    left=[sum(z in f for f in fs) for z in range(4)]
    def go(i,ms):
     if i==len(A):
      if any(not good(T[a],T[b],(ms&bitset[a,b]).bit_count()) for a,b in E):return
      counts[T[0],len(E),'mask']+=1
      if not any(target(d,(b&ms).bit_count()) for b,d in CYC):
       counts[T[0],len(E),'survive']+=1
       counts[T,len(E),'survivor_types']+=1
       counts['edgeword',tuple(T[1:]),len(forced&F[1]&F[2]),((ms&bitset[1,2]).bit_count(),(ms&bitset[2,3]).bit_count())]+=1
       counts[T,tuple((ab,(ms&bm).bit_count()) for ab,bm in sorted(bitset.items())),'signature']+=1
       if sum(w for k,w in counts.items() if k[-1]=='survive')<=8:
        print("SURVIVE",T,ms,flush=True)
      return
     fx=fs[i]
     for z in fx:left[z]-=1
     if all(need[z]<=left[z] for z in fx):go(i+1,ms)
     if all(need[z]>0 for z in fx):
      for z in fx:need[z]-=1
      if all(need[z]<=left[z] for z in fx):go(i+1,ms|1<<A[i])
      for z in fx:need[z]+=1
     for z in fx:left[z]+=1
    if all(0<=n<=l for n,l in zip(need,left)):go(0,mask(forced))
for D,R in rows():
 if set(D)!={(1,2),(2,3)}:continue
 E={(0,1),(0,2),(0,3)}|set(D)
 fixed={i for i,w in enumerate(R) if set(w) in ({0,1,2},{0,2,3}) and len(w)==3}
 if len(fixed)!=2:continue
 other=[i for i,w in enumerate(R) if i not in fixed and len(w)==3]
 for S in product([0,1],repeat=len(other)):
  fill=fixed|{i for i,b in zip(other,S) if b}
  for T in product([(6,3)],[(9,2),(9,3)],big,big):
   ds=[t[0] for t in T]
   seats=[[ (i,j) for i,w in enumerate(R) if i not in fill for j,v in enumerate(w) if v==a] for a in range(4)]
   for P in product(*[list(compositions(ds[a]-sum(a in eg for eg in E),len(seats[a]))) for a in range(4)]):
    L={k:l for A,X in zip(seats,P) for k,l in zip(A,X)}
    G,F,C=patch(R,L,fill,ds)
    counts[T[0],len(E),'patch']+=1
    anchor=min(C.values())
    seq=[anchor]
    while len(seq)<6:
     seq.append(min((G[seq[-1]]&F[0])-set(seq)))
    assert seq[0] in G[seq[-1]]
    for forced in [set(seq[::2]),set(seq[1::2])]:
     checkmask(T,E,G,F,forced,counts)

print(sorted((repr(k),v) for k,v in counts.items()))
l={(7,4):'B',(8,3):'O',(9,2):'N'}
S=set()
for K,v in counts.items():
 if K[0]!='edgeword':continue
 _,tt,hinge,t=K
 if any(z not in l for z in tt):continue
 x=''.join(l[z] for z in tt)
 S.add((x,hinge,t));S.add((x[::-1],1-hinge,t[::-1]))
assert len(S)==12
assert not any(K[0]=='edgeword' and K[1][0]==(9,3) for K in counts)
R=set()
for r in product('BON',repeat=6):
 if 'N' not in r:continue
 for far in product((0,1),repeat=6):
  if any(r[i]=='N' and far[i-1]+far[i]>1 for i in range(6)):continue
  w=[i%2+far[i] for i in range(6)]
  if any((r[i]=='N' or r[(i+2)%6]=='N') and (''.join(r[(i+j)%6] for j in range(3)),i%2,(w[i],w[(i+1)%6])) not in S for i in range(6)):continue
  R.add((''.join(r),far))
assert R=={('NNNNNN',(0,1,0,1,0,1)),('NNNNNN',(1,0,1,0,1,0))}
for _,far in R:
 w=tuple(i%2+x for i,x in enumerate(far))*2
 assert any(target(28,7-sum(w[i:i+3])) for i in range(6))
print('Alternating H3 exact window words:',len(S),'; cyclic rows:',sorted(R),'; all hit')
