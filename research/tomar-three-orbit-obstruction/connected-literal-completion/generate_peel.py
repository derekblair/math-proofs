"""Generate ordinary Lean forced-edge peeling certificates from literal held aux."""
import json
from itertools import combinations
from collections import Counter
W=json.load(open('PAIR-CONNECTED.json'))
def fmt(x):
 if isinstance(x,(list,tuple)):return '['+', '.join(map(fmt,x))+']'
 return str(x)
def E(a,b):return 27*min(a,b)+max(a,b)
T=[tuple(t)for t in W['T']]; data=[]
for R in W['cert']:
 B=[T[i]for C in R for i in C]
 used={p for t in B for p in combinations(t,2)}
 U=set(combinations(range(27),2))-used
 assert len(used)==243 and len(U)==108
 M=[0]*729; cert=[]
 while U:
  P=[p for p in combinations(range(27),3)if set(combinations(p,2))<=U]
  F=Counter(e for p in P for e in combinations(p,2))
  e=next(q for q in sorted(U) if F[q]==1)
  t,=(p for p in P if set(e)<set(p))
  u,=set(t)-set(e)
  cert.append((*e,u))
  for p in combinations(t,2):
   M[E(*p)]=len(cert);U.remove(p)
 assert len(cert)==36 and all(sorted((*a,b))in [list(t)for t in T]for *a,b in cert)
 stages=[[[q for q in range(27)if M[E(p,q)]>i]for p in range(27)]for i in range(37)]
 data.append((B,stages,cert))
with open('ForcedPeel.lean','w')as f:
 f.write('''
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
namespace ConnectedPeel
abbrev Step := Nat × Nat × Nat
''')
 for i,(p,m,c)in enumerate(data):
  f.write(f'def held{i} : List Step := ['+', '.join(f'({a},{b},{c})'for a,b,c in p)+']\n')
  f.write(f'def start{i} : List (List Nat) := ' +fmt(m[0])+'\n')
  fmtq=lambda z:f'({z[0]},{z[1]},{z[2]})'
  f.write(f'def cert{i} : List (Step × List (List Nat)) := ['+', '.join('('+fmtq(z)+', '+fmt(w)+')'for z,w in zip(c,m[1:]))+']\n')
 f.write(open('peel_fast_tmpl.lean').read())
