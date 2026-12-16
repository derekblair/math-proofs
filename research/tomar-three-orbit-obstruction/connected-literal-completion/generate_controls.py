import json
from itertools import combinations,product
from collections import Counter
V={p for p in product(range(3),repeat=3)if next((v for v in p if v),0)==1}
def arr(x):
 if isinstance(x,(list,tuple)):return '['+', '.join(map(arr,x))+']'
 return str(x)
W=[json.load(open('CONTROLS0.json'))['(27,)'],
   json.load(open('CONTROLS1.json'))['(27,)'],
   json.load(open('CONTROLS1.json'))['(9, 9, 9)']]
profiles=[]
for w in W:
 T=[tuple(t)for row in w['parallel']for t in row];I={t:i for i,t in enumerate(T)}
 assert len(T)==len(I)==117
 assert Counter(p for t in T for p in combinations(t,2))==Counter(combinations(range(27),2))
 assert all(len({x for t in C for x in t})==27 for C in w['parallel'])
 assert {tuple(p)for p in w['labels']}==V and all(tuple(l)in V for l in w['lines'])
 assert len(set(map(tuple,w['lines'])))==2
 res=[[[I[tuple(t)]for t in row]for row in A]for A in w['orthogonal']]
 graph=[]
 for i,n in enumerate(w['lines']):
  off={r for r,x in enumerate(w['labels'])if sum(a*b for a,b in zip(x,n))%3}
  assert len(off)==9
  assert sorted(sum(res[i],[]))==[a for a in range(117)if a//9 in off]
  assert all(sorted(x for a in row for x in T[a])==list(range(27))for row in res[i])
  assert all({a//9 for a in row}==off for row in res[i])
  E=[set()for p in range(27)]
  for b in I.values():
   if b//9 in off:continue
   for p in T[b]:E[p].update(T[b])
  U=set(range(27));K=[];C=[None]*27;D=[None]*27;P=[None]*27;roots=[]
  while U:
   v=min(U);Q=[v];U.remove(v);P[v]=v;C[v]=len(K);D[v]=0;roots.append(v)
   for a in Q:
    for b in sorted(E[a]&U):
     U.remove(b);Q.append(b);C[b]=len(K);D[b]=D[a]+1;P[b]=a
   K.append(len(Q))
  graph.append((C,D,P,roots,K))
 assert all(len(set(x)&set(y))<=1 for x in res[0]for y in res[1])
 w['flat']=T;w['index']=res;w['graphs']=graph
 profiles.append([z[-1]for z in graph])
assert profiles==[[[27],[27]],[[27],[27]],[[27],[9,9,9]]]
print('verified literal pairs with exact graph component sizes',profiles)
with open('ConnectedWitnesses.lean','w')as f:
 f.write('set_option maxRecDepth 10000\nset_option maxHeartbeats 5000000\nnamespace ConnectedWitnesses\n')
 f.write('def F : List (List (List Nat) × List (List Nat) × List (List Nat) × List (List (List Nat))) := [\n')
 for w in W:f.write('('+', '.join(arr(w[x])for x in ('flat','labels','lines','index'))+'),\n')
 f.write(']\n')
 f.write('abbrev Forest := List Nat × List Nat × List Nat × List Nat × List Nat\n')
 f.write('def G : List (List Forest) := ['+', '.join('['+', '.join('('+', '.join(arr(z)for z in g)+')'for g in w['graphs'])+']'for w in W)+']\n')
 f.write(open('connected_witness_tmpl.lean').read())
