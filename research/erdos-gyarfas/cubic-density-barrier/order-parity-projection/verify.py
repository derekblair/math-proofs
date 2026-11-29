from itertools import combinations
def cut(E,P):return sum((a in P)!=(b in P) for a,b in E)
def width(E,O):
 assert set(O)=={x for ab in E for x in ab}
 S=set();w=0
 for u in O:
  S.add(u);w=max(w,cut(E,S))
 return w
for case,z in enumerate(open('distance15.g6'),1):
 n=15;z=z.strip();assert ord(z[0])-63==n
 digits=''.join(f'{ord(c)-63:06b}' for c in z[1:])
 E=[(a,b) for d,(a,b) in zip(digits,((a,b) for b in range(n) for a in range(b))) if d=='1']
 adj=[0]*n
 for a,b in E:adj[a]|=1<<b;adj[b]|=1<<a
 assert all(x.bit_count()==4 for x in adj)
 assert all((adj[a]&adj[b]).bit_count()<2 for a,b in combinations(range(n),2))
 # Exact min-over-orders subset DP, with witness checked independently.
 N=1<<n;dp=[0]*N;f=[0]*N;parent=[0]*N
 for P in range(1,N):
  e=P&-P;i=e.bit_length()-1;Q=P^e
  f[P]=f[Q]+4-2*(adj[i]&Q).bit_count()
  w=P;best=n+len(E)
  while w:
   b=w&-w;w^=b
   if dp[P^b]<best:best=dp[P^b];parent[P]=b
  dp[P]=max(best,f[P])
 assert dp[-1]==10
 q=N-1;O=[]
 while q:
  b=parent[q];q^=b;O.append(b.bit_length()-1)
 O.reverse()
 assert width(E,O)==10
 rank={x:i for i,x in enumerate(O)}
 order=[];SE=[]
 for x in O:
  for j,(a,b) in enumerate(E):
   if x in (a,b) and rank[x]==max(rank[a],rank[b]):order.append(n+j)
  order.append(x)
 for j,(a,b) in enumerate(E):SE.extend([(a,n+j),(b,n+j)])
 assert width(SE,order)==10
 assert sum(a<n for a in order)==15
 assert all(sum(y==n+j for x,y in SE)==2 for j in range(len(E)))
 print('isotype',case,'exact cutwidth 10, subdivision order actual width 10; even independent support 15')
# Independent direct arithmetic for the sole constant needed by the theorem.
P=list(combinations(range(6),2));best=0
for a in range(1<<len(P)):
 t=a.bit_count()
 if t<=best:continue
 R=[0]*6
 for j,(x,y) in enumerate(P):
  if a>>j&1:R[x]|=1<<y;R[y]|=1<<x
 if all((R[x]&R[y]).bit_count()<2 for x,y in P):best=t
assert best==7
print('Independent all-labelled six-vertex maximum C4-free edges: 7')
