# Independent certificate verifier: do all geometry checks on fragment bank up
# front, then run a pure finite type-CSP closure with verified forbidden tuples.
from pathlib import Path
from collections import Counter
import ast
from blind import setup,DOM,TYPES
from reuse import canon,parts
from orderkey import ring,key,visible,lift_order,detect_placed
from weld_strong import query as native
from weld_crossing import query as topological
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[88]));mark=9
assert len(G)==15 and G[mark]==6 and G.count(6)==1
P={(a,r):i for i,(a,r) in enumerate(zip(ring(G),G)) if i!=mark}
def read(p):
 R=[ast.literal_eval(l) for l in Path(p).read_text().splitlines()]
 assert len(R)==len(set(R));return R
seed=read('SEEDS.log');learned=read('LEARNED.log')
assert len(seed)==457 and len(learned)==185
for Q in seed:
 assert canon(Q)==Q and all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert native(Q)[0] is False
for Q,O in learned:
 assert set(O)==visible(Q) and key(Q,O)==(Q,O)
 assert all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert topological(Q,lift_order(O))[0] is False
def check_scope(G,mark):
 P={(a,r):i for i,(a,r) in enumerate(zip(ring(G),G)) if i!=mark}
 a=set()
 for Q in seed:
  for V in parts(Q):
   if all((x,r) in P and TYPES.index(f) in DOM[r] for x,r,f in V):
    a.add(tuple(sorted((P[x,r],TYPES.index(f)) for x,r,f in V)))
 B=set()
 for Q,O in learned:
  for V in detect_placed(Q,O,G,mark):
   if all(TYPES.index(f) in DOM[G[i]] for i,f in V):B.add(tuple((i,TYPES.index(f)) for i,f in V))
 assert len(a)==172 and len(B-a)==247 and len(a|B)==419
 T,n,b=setup(G,mark);assert b and n==9 and len(T)==97
 S=Counter()
 def residual(D):
  queue=[D]
  while queue:
   X=queue.pop();S['nodes']+=1
   while True:
    Y=list(X)
    for I,W in T:
     U=[w for w in W if all(w[j] in X[i] for j,i in enumerate(I))]
     if not U:
      Y=None
      break
     for j,i in enumerate(I):Y[i]=Y[i].intersection(w[j] for w in U)
    if Y is None:break
    for W in sorted(a|B):
     if any(f not in X[i] for i,f in W):continue
     I=[i for i,f in W if len(X[i])>1]
     if not I:
      Y=None
      break
     if len(I)==1:Y[I[0]]=Y[I[0]]-{f for i,f in W if i==I[0]}
    if Y is None or not all(Y):break
    Y=tuple(Y)
    if Y==X:
     J=[(len(t),i) for i,t in enumerate(Y) if i!=mark and len(t)>1]
     if not J:return Y
     _,i=min(J)
     queue.extend(Y[:i]+(frozenset({f}),)+Y[i+1:] for f in sorted(Y[i],reverse=True))
     break
    X=Y
  return None
 D=tuple(frozenset({-1}) if i==mark else DOM[r] for i,r in enumerate(G))
 assert residual(D) is None
 return a,B,S['nodes']
print('geometry',''.join(map(str,G)),'mark',mark,'span',G[mark])
A,C,n=check_scope(G,mark)
print('verified seed keys',len(seed),'order keys',len(learned),'active clauses',len(A|C),'pure CSP nodes',n,'zero residual')
def move(X,fn):
 return {tuple(sorted((fn(i),a) for i,a in c)) for c in X}
for label,V,m,fn in [('rotated',G[1:]+G[:1],(mark-1)%15,lambda i:(i-1)%15),('reflected',G[::-1],14-mark,lambda i:14-i)]:
 a,b,z=check_scope(V,m)
 assert a==move(A,fn) and b==move(C,fn)
 print(label,''.join(map(str,V)),'mark',m,'placed clause families preserved',len(a),len(b),'pure CSP nodes',z,'zero residual')
