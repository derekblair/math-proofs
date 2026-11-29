"""Independent replay of the chart-generation stage (only seed022.TD).
Uses masks of all 3360 possible ordered missing-direction nets instead of
intersection clique pruning and computes exact labelled class comparisons separately."""
from pathlib import Path
from itertools import combinations, permutations, product
import sys
from collections import Counter
from gen_nets import nets,N
from validate_charts import entries
nset={frozenset(t):i for i,t in enumerate(nets)}
remaining=[]
net_lookup={}
# Reconstruct each completed chart from its 9 selected distinct internal triples.
for S in N:
 groups=sorted(tuple(sorted(r))for r in combinations(S,3)if not any(x&y for x,y in combinations(r,2)))
 assert len(groups)==4
 for j,r in enumerate(groups):
  k=nset[frozenset(S)-set(r)]
  net_lookup[k]=(groups,j,{t:i for i,g in enumerate(groups)for t in g})
allowed=[0]*512
for j,R in enumerate(nets):
 for r in R:allowed[r]|=1<<j
ALL=(1<<81)-1
blank=(1<<3360)-1
T=[tuple(map(int,l.split()))for l in Path(sys.argv[1]).read_text().splitlines()]
out={}
summ=Counter()
def packets(roles,taken,h,ind):
 if not roles:
  yield (ind,[(511^v)for v in taken]);return
 d,*left=roles
 for i in range(9*d,9*d+9):
  P=[1<<x for x in T[i]]
  if any(p&q for p,q in zip(P,taken)):continue
  yield from packets(left,[p|q for p,q in zip(P,taken)],h+1,ind|1<<i)
def bits(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m^=b
PM=list(permutations(range(4)))
for excluded in combinations(range(9),3):
 m=sum(1<<i for i in excluded)
 omit=sum(511<<(9*i)for i in excluded)
 C=list(packets([i for i in range(9)if i not in excluded],(0,0,0),0,0));summ['packets']+=len(C)
 A=[[]for _ in T]
 for j,(mask,t) in enumerate(C):
  for i in bits(mask):A[i].append(j)
 def search(U,ways,used,S):
  if not U:
   if any(x.bit_count()!=1 for x in ways):raise AssertionError('nonunique completion')
   Q=[net_lookup[next(bits(x))]for x in ways];alignment=set()
   for p,q in product(PM,repeat=2):
    if p[Q[1][1]]!=Q[0][1] or q[Q[2][1]]!=Q[0][1]:continue
    if all(len({Q[0][2][a],p[Q[1][2][b]],q[Q[2][2][c]]})==3 for _,(a,b,c) in S):
     alignment.add(tuple(zip(range(4),p,q)))
   if not alignment:return
   K=tuple(v for q in Q for g in q[0] for v in g)
   R=frozenset(frozenset((*bits(d),*(81+512*f+b for f,b in enumerate(s))))for d,s in S)
   key=(K,m|(1<<(9+Q[0][1])),R)
   assert key not in out
   out[key]=alignment
   return
  best=None;memory={}
  for i in bits(U):
   choices=[]
   for j in A[i]:
    if j not in memory:
     r,v=C[j]
     memory[j] = not (r&~U) and all(not ((u>>t)&1) and bool(w&allowed[t])for t,w,u in zip(v,ways,used))
    if memory[j]:choices.append(j)
    if best is not None and len(choices)>=len(best):break
   if not choices:return
   if best is None or len(choices)<len(best):best=choices
   if len(best)==1:break
  for j in best:
   r,v=C[j]
   search(U^r,[w&allowed[t]for w,t in zip(ways,v)],[m|(1<<t)for m,t in zip(used,v)],S+[C[j]])
 search(ALL^omit,[blank]*3,[0]*3,[])
reference=entries(sys.argv[1],sys.argv[2])
assert set(reference)==set(out) and all(reference[x][0]==out[x]for x in out)
print('independent complete reconstruction agrees:',len(out),'packet charts from',summ['packets'],'six-cross packets.')
