from ast import literal_eval
from collections import Counter
from itertools import product
T=[literal_eval(x) for x in open('WITNESS.txt').read().splitlines()]
edges=[]; nxt=5
def rec(t):
    global nxt
    if type(t)==int:return t
    i=nxt;nxt+=1
    for x in t:edges.append(tuple(sorted((i,rec(x)))))
    return i
edges.append(tuple(sorted(tuple(map(rec,T)))))
edges.sort()
A=[[] for _ in range(nxt)]
for i,(a,b) in enumerate(edges):A[a].append(i);A[b].append(i)
assert len(edges)==len(set(edges)) and all(len(a)==3 for a in A[5:])
assert all(len(a)>=3 for a in A[:5])
seen={0}
while True:
    t=seen|{b for a,b in edges if a in seen}|{a for a,b in edges if b in seen}
    if t==seen:break
    seen=t
assert len(seen)==nxt
def profile(t,p):
    if type(t)==int:return {p<<(2*t)}
    a,b=[i for i in (1,2,3) if i!=p]
    return ({x^y for x in profile(t[0],a) for y in profile(t[1],b)} |
            {x^y for x in profile(t[0],b) for y in profile(t[1],a)})
P,Q=[profile(t,1) for t in T]
print("FLUX",len(P),len(Q),len(P&Q))
assert not (P&Q)
def optimum(t,p,m):
 if type(t)==int:return int((m>>t&1)!=p)
 return min(optimum(t[0],q,m)+optimum(t[1],q,m)+int(p!=q) for q in (0,1))
cuts=[min(optimum(T[0],p,m)+optimum(T[1],p,m) for p in (0,1)) for m in range(32)]
assert all(cuts[M]>=(3 if M.bit_count() in (1,4) else 4) for M in range(1,31))
exc=[i for i in range(5) if cuts[1<<i]==3]
assert len(exc)==3
print("VERTICES",nxt,"EDGES",len(edges),"MARK DEGREES",[len(a) for a in A[:5]])
print("EXCEPTION MARKS",exc)
print("EDGES",edges)
print("CUTS",cuts)

# Independent CSP for the actual quotient and arbitrary marked degree.
vsum=[0]*nxt
rem=list(map(len,A))
def solve(todo):
 if not todo:return True
 best=min(todo,key=lambda i:(min(rem[a] for a in edges[i]),sum(rem[a] for a in edges[i])))
 a,b=edges[best]; cand={1,2,3}
 for v in (a,b):
  if rem[v]==1:cand&={vsum[v]}
  if rem[v]==2:cand-={vsum[v]}
 for q in cand:
  rem[a]-=1;rem[b]-=1;vsum[a]^=q;vsum[b]^=q
  if solve(todo-{best}):return True
  rem[a]+=1;rem[b]+=1;vsum[a]^=q;vsum[b]^=q
 return False
assert not solve(set(range(len(edges))))
print("PASS literal graph nonzero F2^2-flow impossible")

# Gray-code traversal checks every raw vertex cut independently. Only the
# toggled vertex's incident edges can change the size.
raw=[99]*32
reps=[None]*32
prev=c=0
for i in range(1<<nxt):
 g=i^(i>>1)
 if i:
  v=(g^prev).bit_length()-1
  for k in A[v]:
   a,b=edges[k]
   c+=1-2*(((prev>>a)^(prev>>b))&1)
 if c<raw[g&31]:raw[g&31]=c;reps[g&31]=g
 prev=g
assert raw==cuts
print("RAW CUT WITNESSES",reps)
print("PASS all raw 2^21 cuts agree with the tree DP")
