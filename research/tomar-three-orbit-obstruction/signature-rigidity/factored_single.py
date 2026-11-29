"""Independent factored fixed-one scan. Uses side-local masks, then a bitset clique test."""
from itertools import combinations,product
from math import prod
from collections import defaultdict,Counter
from signature import Fixed,read
from search import GOOD,chart

def pairedges(cs):
 return sum(1<<(117*a+b) for r in cs for a,b in combinations(sorted(r),2))
def build(F,regions,C,side,offset):
 for P in regions:
  own={a:j+offset for j,X in enumerate(P)for a in X}
  kept={}
  for z,Y in enumerate(C):
   v=sum(1<<j for j in {own[a] for a in Y[side]})
   if v.bit_count()==len(Y[side]):kept[z]=v
  yield P,kept

def one(path):
 _,T,A,_=read(path)
 for i,u in enumerate(A):
  F=Fixed(T,[u])
  N,O=F.sigs[()],F.sigs[(0,)]
  C=F.classes(range(117))
  D=[(tuple(a for a in r if not F.tags[a]),tuple(a for a in r if F.tags[a]))for r in C
     if sum(bool(F.tags[a])for a in r)==6]
  MD=list(build(F,F.split(N,F.classes(N)),D,0,0))
  MD2=list(build(F,F.split(O,F.classes(O)),D,1,4))
  const={0,1,2,3}
  hist=Counter();picks=Counter(); stats=Counter()
  for (P,Mo),(Q,Mi) in product(MD,MD2):
   B=P+Q
   L=defaultdict(list)
   if len(Mo)>len(Mi):
    for j,k in Mi.items():
     if j in Mo:L[k|Mo[j]].append(D[j][0]+D[j][1])
   else:
    for j,k in Mo.items():
     if j in Mi:L[k|Mi[j]].append(D[j][0]+D[j][1])
   V=[]
   for R,rows in L.items():
    S={j for j in range(13) if R>>j&1}
    U=[b for j in S for b in B[j]]
    group=[(p,pairedges(p)) for p in F.split(U,rows)]
    if group:
     stats['new_resolutions']+=len(group)
     V.append((set(range(13))-S,group))
   best=1+bool(V)
   # Reconstruct all compatible triples; only a compatible third new line can form a four.
   for j,k in combinations(range(len(V)),2):
    m,X=V[j];n,Y=V[k]
    if len(m&n)!=1:continue
    for a,b in product(X,Y):
     if a[1]&b[1]:continue
     best=3;stats['triples']+=1
     for z,(s,R) in enumerate(V):
      if z in (j,k) or len(s&m)!=1 or len(s&n)!=1 or chart((const,m,n,s)) not in GOOD:continue
      for c,w in R:
       if w&(a[1]|b[1]):continue
       print('FOUR',i,B,u,a[0],b[0],c,flush=True);return True
   hist[best]+=1;picks[len(V)]+=1
  print(path,'fixed',i,'base re-resolutions',len(MD)*len(MD2),'one-fixed compatible candidate classes',len(C),
        'max compatible histogram',dict(hist),'live additional mask counts',dict(picks),'stats',dict(stats),flush=True)
 return False
if __name__=='__main__':
 import sys
 one(sys.argv[1] if len(sys.argv)>1 else 'THREE-WITNESS.json')
