from itertools import product
K=(8,16,32)
def ok(seq,M):
 n=len(seq);m=sum(M>>i&1 for i in seq)
 return not any(n+m<=z<=n+2*m for z in K)
def arc(n,s,i,j,d):
 l=[i]
 while l[-1]!=j:l.append((l[-1]+d)%n)
 return [s+x for x in l]
def pairs(ds,fac=(2,4,4)):
 N=sum(ds)-6
 ans=[]
 tested=0; splits=0
 for r in product(*(range(1,d-2) for d in ds)):
  s=tuple(d-2-x for d,x in zip(ds,r));A,B=sum(r),sum(s)
  if min(A,B)<6 or A>B or (A==6 and max(r)>3) or (B==6 and max(s)>3):continue
  if r.count(1)>1 or s.count(1)>1:continue
  splits+=1
  ix=(0,r[0],r[0]+r[1]);iy=(0,s[0],s[0]+s[1])
  edges=[(ix[i],A+iy[i]) for i in range(3)]
  seqs=[];F=[]
  C=[list(range(A)),list(range(A,N))]
  for i in range(3):
   j=(i+1)%3
   vs=[arc(A,0,ix[i],ix[j],d)+arc(B,A,iy[j],iy[i],e) for d,e in product((1,-1),repeat=2)]
   C+=vs
   F.append(vs[1]) # d=+1, e=-1
  def bmask(vs):return sum(1<<i for i in vs)
  F=list(map(bmask,F)); E=list(map(bmask,edges))
  assert [f.bit_count()for f in F]==list(ds)
  ints=[[m for m in range(c.bit_count()+1) if not any(c.bit_count()+m<=z<=c.bit_count()+2*m for z in K)] for c in map(bmask,C)]
  C=list(zip(map(bmask,C),map(set,ints)))
  for M in range(1<<N):
   if tuple((M&f).bit_count() for f in F)!=fac:continue
   if tuple((M&E[i]).bit_count()for i in (0,1))!=(1,1):continue
   tested+=1
   if any((M&c).bit_count() not in x for c,x in C):continue
   ans.append((r,s,tuple(i for i in range(N) if M>>i&1),tuple((M&e).bit_count()for e in E)))
 print("COLLAR splits",splits,"valid mark assignments",tested)
 return ans
Z=pairs((7,7,7))
assert not Z
print('PASS mixed B2/B4/B4 collar, survivors',len(Z))
