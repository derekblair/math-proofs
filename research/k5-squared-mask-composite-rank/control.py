from itertools import product
from collections import Counter
P=101
def rank(M):
 if not M:return 0
 M=[r[:] for r in M]
 i=0
 for j in range(len(M[0])):
  k=next((k for k in range(i,len(M)) if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i]
  a=pow(M[i][j],-1,P)
  for k in range(i+1,len(M)):
   c=M[k][j]*a%P
   M[k]=[(u-c*v)%P for u,v in zip(M[k],M[i])]
  i+=1
  if i==len(M):break
 return i
def fixture(n,flips):
 G=[(i,j) for i in range(5) for j in range(i+1,5)]
 A=B=list(product(range(n),range(2)))
 C=[(i,0,s) for i,s in product(range(n),range(2))]+[(i,1,0) for i in range(n)]
 D=[(i,0,0) for i in range(n)]+[(i,1,s) for i,s in product(range(n),range(2))]
 E=[(i,) for i in range(n)]
 V=[A,B,C,D,E]
 def S(u,v):return 1+int(u[0]==v[0])
 def w(i,j,u,v):
  if i>j:return w(j,i,v,u)
  if j==4:return S(u,v)
  if (i,j)==(0,1):return int(u[0]==v[0])
  if (i,j)==(2,3):return (u[0]-v[0])*((-1)**(u[0]+2*v[0]+u[2]*v[2]) if flips else 1)%P if u[1]==v[1] else 0
  if (i,j)==(0,2):
   if v[1]==0:return int(u[1]==v[2])
   return S(u,v) if u[1]==0 else 1
  if (i,j)==(1,2):
   if v[1]==0:return int(u[1]==v[2])
   return pow(S(u,v),-1,P) if u[1]==1 else 1
  if (i,j)==(0,3):
   if v[1]==1:return int(u[1]==v[2])
   return S(u,v) if u[1]==0 else 1
  if (i,j)==(1,3):
   if v[1]==1:return int(1-u[1]==v[2])
   return pow(S(u,v),-1,P) if u[1]==0 else 1
  raise AssertionError()

 rows={(i,j):[(u,v) for u in V[i] for v in V[j] if w(i,j,u,v)] for i,j in G}
 sh=rank([[int(w(2,3,c,d)!=0) for d in D] for c in C]); ab=rank([[w(0,1,a,b) for b in B] for a in A])
 assert sh==2*n and ab==n
 mr=rank([[w(2,3,c,d)**2%P for d in D] for c in C]);assert mr<=6
 wedges=[]
 for i,j in G:
  rs=[rank([[w(i,k,u,z)*w(j,k,v,z)%P for z in V[k]] for u,v in rows[i,j]]) for k in range(5) if k not in (i,j)]
  assert sorted(rs)[1]>=n-1
  wedges.append(sorted(rs)[1])
 matches=[]
 for g in G:
  for h in G:
   if g>=h or set(g)&set(h):continue
   i,j=g;k,l=h
   r=rank([[w(i,k,a,c)*w(i,l,a,d)*w(j,k,b,c)*w(j,l,b,d)%P for c,d in rows[h]] for a,b in rows[g]])
   assert r==4 if (g,h)==((0,1),(2,3)) else r>=n-1
   matches.append(r)
 live={g:set() for g in G}; brute=0
 for z in product(*V):
  y=1
  for i,j in G:
   y=y*w(i,j,z[i],z[j])%P
   if not y:break
  if y:
   brute=(brute+y)%P
   for i,j in G:live[i,j].add((z[i],z[j]))
 assert all(live[g]==set(rows[g]) for g in G)
 fact=0; norms=0
 for x,y in product(range(2),repeat=2):
  def profile(c,d):
   return int(((c[1]==0 and c[2]==x and d[1]==0) if x==y else (c[1]==1 and d[1]==1 and d[2]==x)))
  for a,b in rows[0,1]:
   if a[1]==x and b[1]==y:
    for c,d in rows[2,3]:
     assert w(0,2,a,c)*w(1,2,b,c)*w(0,3,a,d)*w(1,3,b,d)%P==profile(c,d)
  for e in E:
   t=sum(w(0,4,A0,e)*w(1,4,B0,e) for A0,B0 in rows[0,1] if (A0[1],B0[1])==(x,y))%P
   z=sum(w(2,4,c,e)*w(3,4,d,e)*w(2,3,c,d)*profile(c,d) for c,d in rows[2,3])%P
   fact=(fact+t*z)%P
 assert fact==brute
 return sum(map(len,rows.values())),mr,wedges,matches
total=0
for n in range(2,8):
 for flips in [False,True]:
  e,rr,w,H=fixture(n,flips);total+=e
print(dict(cases=12,supportRankChecks=24,weightedSupportRankChecks=12,pairPartitionRanks=180,wedgeRanks=360,allLiveEdges=total,lastMinWedgeRank=min(w),lastCompositeRanks=H))
