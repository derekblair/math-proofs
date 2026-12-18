from collections import Counter
from itertools import product, combinations

# F_2: independently enumerate causal matrix instances and all linear
# projections using direct finite sets, not a rank elimination algorithm.
def span(rows):
    a={0}
    for r in rows: a |= {x^r for x in a}
    return a
def conv(p,x):
    y=0
    while x:
        bit=x&-x; y ^= p[bit.bit_length()-1]; x ^= bit
    return y
def powersubsets(a):
    for m in range(len(a)+1):
        yield from combinations(a,m)
def size_log(s):
    assert s and s & (s-1) == 0
    return s.bit_length()-1
def spectrum_cut(k,b):
    # E is b new independent coordinates at each step; K_t is span of
    # projections of the last row U. Z only counts as a target, and
    # future individual fresh Z rows have zero past contribution.
    K=[]; old=[0]*b
    for t in range(k):
        old=[w ^ (1<<(b*t+i)) for i,w in enumerate(old)]
        K.append(span(old))
    Y=span(1<<(b*t+i) for t in range(1,k) for i in range(b))
    return K,Y
pr=0
for k,b in [(2,1),(3,1),(4,1),(2,2),(3,2),(2,3)]:
    K,Y=spectrum_cut(k,b)
    best_peak=b+1; best_total=k*b+1
    for v in product(Y,repeat=b):
        pi=v+tuple(1<<i for i in range(b,k*b))
        dims=[size_log(len({conv(pi,x) for x in cut})) for cut in K]
        for I in powersubsets(list(range(k))):
            union=span(x for i in I for x in K[i])
            assert sum(dims[i] for i in I)>=size_log(len(union & Y))
        best_peak=min(best_peak,max(dims))
        best_total=min(best_total,sum(dims)); pr+=1
    assert (best_peak,best_total)==(b-b//k,b*(k-1))
print('enumerated F2 projections and all cut subsets',pr)

# Literal conditioning: evaluate each balanced public cut snapshot
# on every possible input transcript through 3 x 3.
num=0
for k in range(2,5):
  for b in range(1,4):
    for B in product(range(b+1),repeat=k):
      if sum(B)<b*(k-1): continue
      a=0; public=[]
      for u in B:
        public.append(((1<<(b-u))-1)<<a)
        a+=b-u
      assert a<=b
      ref=None
      for z in product(range(1<<b),repeat=k-1):
        dist=Counter()
        for x in range(1<<b):
          u=x; obs=[]
          for t in range(k):
            if t: u ^= z[t-1]
            obs.append(u & public[t])
          dist[tuple(obs)]+=1; num+=1
        if ref is None: ref=dist
        assert ref==dist
print('literal input traces (all feasible heterogeneous budgets)',num)

# Independent target/capture conditional tables for ramp blocks over F_5.
# Use all 25 target pairs; each observed set of up to 2 shares is
# uniform (empty set included). Verify any 4 reconstruct.
q=5; m=5; tau=4; f=2; loc=range(m)
C=[(I, {}) for I in combinations(loc,tau)]
queries=list(I for j in range(f+1) for I in combinations(loc,j))
n=0
for target in product(range(q), repeat=tau-f):
    tab=[Counter() for I in queries]
    for mask in product(range(q),repeat=f):
        p=mask+target
        y=tuple(sum(c*pow(x,e,q) for e,c in enumerate(p))%q for x in loc)
        for I,T in C:
            u=tuple(y[i] for i in I)
            assert u not in T
            T[u]=p
        for j,I in enumerate(queries):
            tab[j][tuple(y[i] for i in I)]+=1; n+=1
    for I,T in zip(queries,tab):
        assert len(T)==q**len(I) and set(T.values())=={q**(f-len(I))}
assert all(len(T)==q**tau for _,T in C)
print('actual ramp-share conditioning counts',n,'reconstructions',sum(len(T) for _,T in C))

# Terminal public projection onto a prescribed r coordinates. Verify the
# exact feasibility inequalities via an independently enumerated packing
# of coordinate assignments (each coordinate visible at only one time).
# Also enumerate every feasible budget's full conditional transcript.
classifications=traces=0
for k in range(2,5):
  for b in range(1,4):
    for r in range(b+1):
      options=[]
      for times in product(range(k+1),repeat=b-r):
        # k means this coordinate never publicly persisted.
        vis=[0]*k; vis[-1]=(1<<r)-1
        for i,t in enumerate(times,r):
          if t<k: vis[t] |= 1<<i
        demand=tuple(b-m.bit_count() for m in vis)
        options.append((demand,vis))
      for h in product(range(b+1),repeat=k):
        yes=sum(h)>=(k-1)*b and sum(h[:-1])>=(k-2)*b+r
        possible=[v for costs,v in options if all(c<=d for c,d in zip(costs,h))]
        assert yes==bool(possible)
        classifications+=1
        if not possible: continue
        masks=possible[0]; baseline=None
        for z in product(range(1<<b),repeat=k-1):
          d=Counter()
          for x in range(1<<b):
            u=x; obs=[]
            for t in range(k):
              if t: u ^= z[t-1]
              obs.append(u&masks[t])
            d[tuple(obs)+(u&((1<<r)-1),)]+=1
            traces+=1
          if baseline is None: baseline=d
          assert baseline==d
print('terminal-public capacities',classifications,'literal traces',traces)

# All 64 deterministic choices in a 2-cut binary adaptive controller:
# choose first custodian from its visible coordinate; choose second from
# prior opened share and current visible coordinate. No mask carried over.
adap=0
for policy0 in range(4):
  for policy1 in range(16):
    baseline=None
    for z in range(4):
      dist=Counter()
      for x,r0,r1 in product(range(4),range(2),range(2)):
        final=x^z
        v0=x>>1; v1=final&1
        i0=(policy0>>v0)&1
        s0=r0^(i0*(x&1))
        i1=(policy1>>(2*s0+v1))&1
        s1=r1^(i1*(final>>1))
        # Public terminal projection is v1; both chosen IDs are recorded.
        dist[v0,i0,s0,v1,i1,s1]+=1; adap+=1
      if baseline is None: baseline=dist
      assert baseline==dist
print('two-cut adaptive selection transcripts',adap)
