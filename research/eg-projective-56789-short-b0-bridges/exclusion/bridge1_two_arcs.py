from geom import *
from glue_quick import extend

def leaf(G,F,M,t,a,b,X):
 d,k=t;n=len(G)
 H=[set(R) for R in G]+[set() for _ in range(d-2)]
 P=[a,*range(n,n+d-2),b]
 for u,v in zip(P,P[1:]):H[u].add(v);H[v].add(u)
 C=cycles(H)
 for Q in combinations(P[1:-1],k):
  mm=M|sum(1<<v for v in Q)
  if not any(target(j,(s&mm).bit_count()) for s,j in C):
   X(H,{**F,len(F):set(P)},mm)

B=(7,0);O=(8,1);N=(9,3); P=(5,0); Q=(5,1); H=(6,0)
def ok(t,u):
 return any(not target(t[0]+u[0]-2,t[1]+u[1]-k) for k in range(min(2,t[1],u[1])+1))
import sys
limit=int(sys.argv[1]) if len(sys.argv)>1 else 2
for r in (2,3):
 for L in (P,Q,H):
  stats=defaultdict(Counter);caps=Counter(); Finals=Counter()
  def opposite(G,F,M,T):
   def back(G,F,M,prev,last,used):
    # Start from corner 0, then walk backwards through 6,5,... on center B.
    i=len(used)
    if i==limit:
     Finals[T,used]+=1;return
    c=(-i)%7
    assert c in F[last]
    if any(c in F[z] for z in F if z not in (0,last)):return
    past=N if not used else used[-1]
    for Y in ((B,O,N) if not used else (B,O,N,P,Q,H)):
     if not ok(past,Y):continue
     if set((past,Y)) in ({N,P},{N,Q},{N,H}):continue
     nxt=len(F)
     def again(H,F,M,E):
      if i+1==6-r and (r+1 not in F[nxt]):return
      back(H,F,M,last,nxt,used+(Y,))
     extend(G,F,M,*Y,(0,last),tuple(z for z in F if z not in (0,last)),c,stats['back',i,Y],again)
   back(G,F,M,-1,1,())

  def full(G,F,M):
   for A in (B,O,N):
    if r==2 and (A==N or not ok(A,L)):continue
    def first(G,F,M,E):
     if r==2:
      if r in F[3]:caps[A]+=1; opposite(G,F,M,(A,))
      return
     # If it contacts the last selected L across a chord, that is optional.
     if 2 in F[1] or 2 in F[2]:return
     for U in (B,O,P,Q,H):
      if not ok(A,U) or not ok(U,L):continue
      def done(G,F,M,E):
       if r in F[4]:caps[A,U]+=1; opposite(G,F,M,(A,U))
      extend(G,F,M,*U,(0,3),(1,2),2,stats[A,U],done)
    extend(G,F,M,*A,(0,1),(2,),1,stats[A],first)
  g=[{(i-1)%7,(i+1)%7} for i in range(7)];f={0:set(range(7))}
  leaf(g,f,0,N,0,1,lambda g,f,m:leaf(g,f,m,L,r,r+1,full))
  print(r,L,dict(stats),caps,Finals,flush=True)
  assert limit==2 and not Finals
  assert caps=={(2,P):{B:20},(2,Q):{B:40},(2,H):{B:20},
                (3,P):{(O,B):150,(B,H):20},(3,Q):{(O,B):30},
                (3,H):{(O,B):70,(B,B):20}}[r,L]
