import json
from itertools import combinations,product
from collections import Counter
def arr(x):
 if isinstance(x,(list,tuple)):return '['+', '.join(map(arr,x))+']'
 return str(x)
W=json.load(open('WITNESSES.json'))
V={p for p in product(range(3),repeat=3)if next((v for v in p if v),0)==1}
for q in W:
 T=[tuple(t)for row in q["parallel"]for t in row]
 assert len(T)==len(set(T))==117
 assert Counter(x for t in T for x in combinations(t,2))==Counter(combinations(range(27),2))
 assert {tuple(l)for l in q['labels']}==V
 assert len(q['lines'])==2 and q['lines'][0]!=q['lines'][1] and all(tuple(n)in V for n in q['lines'])
 assert all(sorted(x for A in row for x in A)==list(range(27))for row in q['parallel'])
 I={t:i for i,t in enumerate(T)}
 def on(r,l):return not(sum(a*b for a,b in zip(q['labels'][r],q['lines'][l]))%3)
 A=[[[I[tuple(t)]for t in row]for row in res]for res in q['orthogonal']]
 for i,R in enumerate(A):
  assert len(R)==9
  role=[r for r in range(13)if not on(r,i)]
  for C in R:
   assert sorted(x for b in C for x in T[b])==list(range(27))
   assert sorted(b//9 for b in C)==role
  assert sorted(sum(R,[]))==[b for b in range(117)if not on(b//9,i)]
 assert all(len(set(C)&set(D))<=1 for C in A[0]for D in A[1])
 q['index']=A;q['flat']=T
print('independent ordinary Python validity checks all three literal double-line witnesses passed')
with open('FibreWitnesses.lean','w')as f:
 f.write('set_option maxRecDepth 10000\nset_option maxHeartbeats 5000000\nnamespace FibreWitnesses\n')
 f.write('def F : List (List (List Nat) × List (List Nat) × List (List Nat) × List (List (List Nat))) := [\n')
 for q in W:f.write('('+', '.join(arr(q[x]) for x in ('flat','labels','lines','index'))+'),\n')
 f.write(']\n')
 f.write(open('witness_tmpl.lean').read())
