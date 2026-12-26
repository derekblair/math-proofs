from itertools import combinations
from fractions import Fraction as F
n = 16
generators = {1, 2, 4, 8, 15}
es = [(u, v) for u, v in combinations(range(n), 2) if u ^ v in generators]
nb = [set() for _ in range(n)]
for u,v in es: nb[u].add(v);nb[v].add(u)
def half(roots,wants=False):
 M=[sum((v in nb[r])<<k for k,r in enumerate(roots)) for v in range(n)]
 labs=sorted(set(M));m=len(labs)
 N={c:M.count(c) for c in labs}; E={(i,j):0 for i in labs for j in labs if i<=j}
 for u,v in es:E[tuple(sorted((M[u],M[v])))]+=1
 best=F(10**9);win=None
 for k in [-1]+[i for i in labs if i]:
  for bits in range(1<<m):
   on=[j for ix,j in enumerate(labs) if bits>>ix&1]
   if 0 in on or k in on:continue
   need=8-sum(N[i] for i in on)
   if need<0:continue
   if k<0:
    if need>N.get(0,0):continue
    xs=[F(0)]
   else:
    lo=max(F(0),F(need-N.get(0,0),N[k]));hi=min(F(1),F(need,N[k]));
    if lo>hi:continue
    xs=[lo,hi]
   def ev(x):
    y=F(need-(0 if k<0 else N[k]*x),N[0]) if N.get(0) else 0
    if not N.get(0) and need!=(0 if k<0 else N[k]*x):return F(10**10)
    def p(c):return 1 if c in on else y if c==0 else x if c==k else 0
    return sum(e*p(i)*p(j) for (i,j),e in E.items())
   if len(xs)==2 and xs[0]<xs[1]:
    a,b=xs; f,g=ev(a),ev(b);c=ev((a+b)/2);u=2*(f+g-2*c);v=g-f-u
    if u>0 and -2*u<v<0:xs.append(a+(b-a)*(-v)/(2*u))
   for x in xs:
    y=ev(x)
    if y<best:best,win=y,(on,k,x)
 return (best,win)
expected = {(0,): F(960,121), (0,1): F(27,4), (0,3): F(6),
            (0,1,2): F(6), (0,1,6): F(6), (0,3,5): F(6)}
for roots, value in expected.items():
    got, _ = half(roots)
    if got != value: raise ValueError((roots, got, value))
edge_pairs = {}
for (u,v),(a,b) in combinations(es,2):
    if len({u,v,a,b}) < 4: continue
    S = (nb[u] | nb[v]) & (nb[a] | nb[b])
    cross = sum(x in nb[y] for x in (u,v) for y in (a,b))
    edges = sum(x in S and y in S for x,y in es)
    key = cross, len(S), edges
    edge_pairs[key] = edge_pairs.get(key,0) + 1
if edge_pairs != {(0,8,4):60, (1,6,3):480, (2,4,4):80}:
    raise ValueError(edge_pairs)
S = (nb[0] | nb[1]) & (nb[6] | nb[7])
if len(S) != 8 or sum(x in S and y in S for x,y in es) != 4:
    raise ValueError(S)
counts = {}
for vertices in combinations(range(n),8):
    S = set(vertices)
    val = sum(x in S and y in S for x,y in es)
    counts[val] = counts.get(val,0) + 1
if min(counts) != 4 or counts[4] != 10 or sum(counts.values()) != 12870:
    raise ValueError(counts)
print("Six exact profile minima:", expected)
print("620 disjoint root-edge pair counts:", edge_pairs)
print("12870 integral halves; ten achieve four edges.")
