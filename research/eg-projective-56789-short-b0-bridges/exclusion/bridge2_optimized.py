from geom import *
from glue_required import extend

def add_leaf(G,F,M,owner,t,X):
    d,k=t
    n=len(G)
    A=F[owner]
    for a,b in ((a,b) for a in sorted(A) for b in sorted(G[a]&A) if a<b):
        if len(G[a])!=2 or len(G[b])!=2:continue
        if any(a in R and b in R for i,R in F.items() if i!=owner):continue
        need=k-(M>>a&1)-(M>>b&1)
        if not 0<=need<=d-2:continue
        H=[set(R) for R in G]+[set() for _ in range(d-2)]
        P=[a,*range(n,n+d-2),b]
        for u,v in zip(P,P[1:]):H[u].add(v);H[v].add(u)
        C=cycles(H)
        for Q in combinations(P[1:-1],need):
            mm=M|sum(1<<v for v in Q)
            if not any(target(j,(s&mm).bit_count()) for s,j in C):
                X(H,{**F,len(F):set(P)},mm)

B0=(7,0); N3=(9,3)
for L in ((5,0),):
 for Z in ((7,0),(8,1)):
  stats=Counter(); caps=Counter(); finish=defaultdict(Counter)
  def full(G,F,M):
    a,b=sorted(F[0]&F[1])
    # Reflection fixing the shared edge is equivalent over all mark masks.
    for v in (a,):
      if any(v in F[i] for i in (2,3)):continue
      def last(G,F,M,E):
        sig=tuple(i for i in (2,3) if F[i]&F[4])
        caps[sig]+=1
        # A B0 common to the endpoints gives a shorter one-heptagon bridge.
        if Z==B0 and sig==(2,3):return
        if any(b in F[i] for i in (2,3,4)):return
        for W in (((7,0),(8,1)) if Z==B0 else ((8,1),)):
          def done(G,F,M,E):
            ss=tuple(i for i in (2,3,4) if F[i]&F[5])
            if W==B0 and 2 in ss and 3 in ss:return
            finish[W,sig][ss]+=1
          extend(G,F,M,*W,(0,1),(2,4),b,finish[W,'tested'],done,(2,) if W!=B0 else ())
      extend(G,F,M,*Z,(0,1),(2,),v,stats,last,(2,) if Z!=B0 else ())
  G=[{(i-1)%7,(i+1)%7} for i in range(7)]
  F={0:set(range(7))}
  def mid(G,F,M):
    add_leaf(G,F,M,0,N3,lambda G,F,M:add_leaf(G,F,M,1,L,full))
  # An unmarked 7-cycle is edge-transitive.
  P=[0,*range(7,12),1]
  H=[set(R) for R in G]+[set() for _ in range(5)]
  for a,b in zip(P,P[1:]):H[a].add(b);H[b].add(a)
  mid(H,{**F,1:set(P)},0)
  print(L,Z,stats,caps,dict(finish),flush=True)
  expected={(7,0):{(7,0):11860,(8,1):73570},(8,1):{(8,1):2080}}[Z]
  assert set(finish)=={(w,'tested') for w in expected}
  assert all(finish[w,'tested']['extension','tested']==k and
             finish[w,'tested']['extension','survive']==0
             for w,k in expected.items())
