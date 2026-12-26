from itertools import product,permutations,combinations
h=4;patt=[];adjs=list(combinations(range(h),2)); pos=[tuple(x) for x in permutations(range(h))]
for W in product((0,1),repeat=len(adjs)):
 A=[[0]*h for _ in range(h)]
 for s,(u,v) in zip(W,adjs):A[u][v]=s;A[v][u]=1-s
 d=sum(A[u][v] for u,v in adjs)
 if any(sum(A[u][v] for u,v in combinations(O,2))>d for O in pos):continue
 patt.append(A)
assert len(patt)==4
for L in range(46):
 R=45-L;witnesses=[]
 for A in patt:
  hit=None
  for p,q,r in permutations(range(4),3):
   if not (A[p][q] and A[r][q]):continue
   l=(L+p+1)//2-sum(A[j][p] for j in range(p))
   if l<8:continue
   m={}
   for x in (p,r):
    off=3-x;k=sum(A[x][y] for y in range(x+1,4))
    m[x]=(R+off+1)//2-k
   if m[r]<13 or m[p]<2 or max(m.values())<15:continue
   hit=(p,q,r,l,m[p],m[r]);break
  if not hit:break
  witnesses.append(hit)
 if len(witnesses)==len(patt):print(L,R,witnesses);break
else:raise RuntimeError('no common L')
