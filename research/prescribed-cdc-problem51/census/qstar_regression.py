"""Exact old dashed non-tree fixture: derive six 5-port tables and solve quotient."""
import itertools,json
from collections import Counter
from pathlib import Path

J=json.loads(Path(__file__).with_name('qstar.json').read_text())
E=[tuple(e)for e in J['edges']]; SE={tuple(e)for e in J['S']}; n=70
H=[e for e in E if e not in SE]
assert len(E)==105 and len(set(E))==105
assert Counter(sum(E,()))=={v:3 for v in range(n)}
def comps(E,V):
 rs=[]
 while V:
  s=min(V);Q=[s];R={s}
  for u in Q:
   for a,b in E:
    if u==b:a,b=b,a
    if u==a and b not in R:R.add(b);Q.append(b)
  rs.append(R);V-=R
 return rs
assert len(comps(H,set(range(n))))==1
assert len(H)-n+1==11
S=comps(SE,set(sum(SE,())))
assert len(S)==5 and all(len(P)==5 for P in S)
bridges={e for e in H if len(comps([f for f in H if e!=f],set(range(n))))!=1}
B=[P for P in comps([e for e in H if e not in bridges],set(range(n)))if len(P)>1]
assert len(bridges)==35 and sorted(map(len,B))==[5,7,7,7,7,7]
def nz4(port):
 # All port words with zero xor. Quotient vertices not in any block
 # only conserve xor; each old cyclic block has its own relation.
 for a in itertools.product((1,2,3),repeat=len(port)):
  s=0
  for c in a:s^=c
  if s==0:yield a

T=[]
for I in B:
 F=[(i,u if u in I else v)for i,(u,v)in enumerate(H)if (u in I)^(v in I)]
 G=[e for e in H if set(e)<=I]
 signatures=[]
 for a,b in itertools.combinations(range(5),2):
  Y=[1]*5;Y[a]=2;Y[b]=3
  load={v:0 for v in I}
  for (_,v),x in zip(F,Y):load[v]^=x
  for x in itertools.product((1,2,3),repeat=len(G)):
   d=load.copy()
   for (u,v),c in zip(G,x):d[u]^=c;d[v]^=c
   if not any(d.values()):signatures.append((a,b));break
 print('ports',F,'minority pairs',signatures)
 rows=set()
 for a,b in signatures:
  for trans in itertools.permutations((1,2,3)):
   Y=[trans[0]]*5;Y[a]=trans[1];Y[b]=trans[2];rows.add(tuple(Y))
 T.append((tuple(i for i,_ in F),tuple(sorted(rows))))

claimed=set.union(*B,*S)
for I in S+[{v}for v in range(n)if v not in claimed]:
 F=tuple(i for i,(u,v)in enumerate(H)if (u in I)^(v in I))
 T.append((F,tuple(nz4(F))))
p=[i for F,R in T for i in F]
assert all(p.count(i)==2 for i in set(p)) and len(T)==16
p=sorted(set(p))
T=[(F,set(A))for F,A in T]
T.append(((min(p),),{(1,)})) # normalize one nonzero color
steps=[]
for _ in range(len(p)):
 v=min(p,key=lambda a:(len(set().union(*(set(F)for F,R in T if a in F))),a))
 bag=[(F,R)for F,R in T if v in F];T=[(F,R)for F,R in T if v not in F]
 X=sorted(set().union(*(set(F)for F,R in bag))-{v}); ix={u:i for i,u in enumerate(X)}
 probes=[(tuple(ix.get(u,-1)for u in F),R)for F,R in bag]
 Z=set()
 for y in itertools.product((1,2,3),repeat=len(X)):
  for z in (1,2,3):
   if all(tuple(y[i]if i>=0 else z for i in f)in R for f,R in probes):
    Z.add(y);break
 T.append((tuple(X),Z));p.remove(v)
 steps.append((v,len(X),len(Z)))
 if not Z:break
assert not T[-1][1]
print('old dashed quotient no NZ4, exact variable elimination steps:',steps)
