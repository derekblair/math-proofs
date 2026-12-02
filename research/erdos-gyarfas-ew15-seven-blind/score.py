import ast,sys
from pathlib import Path
from blind import setup,DOM,TYPES
from orderkey import ring,detect_placed
from reuse import parts
def read(p):return tuple(map(ast.literal_eval,Path(p).read_text().splitlines()))
seed=read('SEEDS.log'); prior=read('PRIOR.log')+read('S10.log')+read('S03.log')+read('S118.log')
def placements(G,m,learned=prior):
 M={m} if isinstance(m,int) else m
 p={(a,r):i for i,(a,r) in enumerate(zip(ring(G),G)) if i not in M}
 def translate(W):
  return tuple(sorted((p[a,r],TYPES.index(f)) for a,r,f in W))
 def fits(a,r,f):
  return (a,r) in p and TYPES.index(f) in DOM[r]
 A={translate(W) for Q in seed for W in parts(Q) if all(fits(*v) for v in W)}
 B={tuple((i,TYPES.index(f)) for i,f in W) for Q,O in learned
    for W in detect_placed(Q,O,G,M) if all(TYPES.index(f) in DOM[G[i]] for i,f in W)}
 return A,B
def domains(G,m):
 M={m} if isinstance(m,int) else m
 return tuple(frozenset({-1}) if i in M else DOM[r] for i,r in enumerate(G))
def tie_rank(G,m):
 # Read the lexicographically least gap word over all rotations and reversals.
 # Symmetric words can have tied readings; either yields an exhaustive search.
 _,i,d=min((tuple(G[(i+d*j)%15] for j in range(15)),i,d)
           for i in range(15) for d in (1,-1))
 return tuple((d*(j-i))%15 for j in range(15))
def solve(G,m,clauses,limit=None,rank=None,on_leaf=None):
 T,n,ok=setup(G,m)
 if not ok:return 0,0,True
 queue=[(domains(G,m),T)]; nodes=leaves=0
 if rank is None:rank=tie_rank(G,m)
 N=sorted(clauses)
 while queue and (limit is None or nodes<limit):
  X,T=queue.pop();nodes+=1
  while True:
   Y=list(X); unspent=[]
   for I,W in T:
    U=tuple(w for w in W if all(a in X[i] for a,i in zip(w,I)))
    if not U: Y=None;break
    for j,i in enumerate(I):Y[i]=Y[i].intersection(w[j] for w in U)
    if len(U)>1:unspent.append((I,U))
   if Y is None:break
   for W in N:
    gap=None
    for i,f in W:
     if f not in X[i] or (len(X[i])>1 and gap is not None):break
     if len(X[i])>1:gap=(i,f)
    else:
     if gap is None:Y=None;break
     i,f=gap;Y[i]=Y[i]-{f}
   if Y is None or not all(Y):break
   Y=tuple(Y);T=tuple(unspent)
   if Y==X:
    I=[(len(d),rank[i],i) for i,d in enumerate(Y) if len(d)>1]
    if not I:
     leaves+=1
     if on_leaf is not None:on_leaf(tuple(next(iter(d)) for d in Y))
     break
    _,_,i=min(I)
    queue.extend((Y[:i]+(frozenset({f}),)+Y[i+1:],T) for f in sorted(Y[i],reverse=True))
    break
   X=Y
 return leaves,nodes,not queue
if __name__=='__main__':
 for k,l in enumerate(Path('breaks.txt').read_text().splitlines()):
  G=tuple(map(int,l))
  if G.count(6)!=1:continue
  m=G.index(6);a,b=placements(G,m)
  leaf,n,done=solve(G,m,a|b,128)
  print(k,m,len(a),len(b-a),leaf,n,int(done),l,flush=True)
