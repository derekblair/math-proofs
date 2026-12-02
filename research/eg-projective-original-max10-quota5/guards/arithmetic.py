from geom import target,combinations
S=[(d,m) for d in range(5,11) for m in range(d+1)
   if d+m<=10 and not target(d,m)]
def a(x,y,t):
 d,m=x;e,n=y
 return t<=min(m,n) and 2-t<=min(d-m,e-n) and not target(d+e-2,m+n-t)
P0=(5,0); P1=(5,1); H0=(6,0); H3=(6,3); B2=(7,2); X0=(10,0)
assert not any(a(x,y,t) for x in ((5,4),(5,5)) for y in S for t in range(3))
assert not any(a(x,y,2) for x in (H3,B2) for y in S)
assert all([y for y in S if a(x,y,1)]==[P1] for x in (H3,B2))
assert [y for y in S if a(B2,y,0) and a(P1,y,0)]==[P0,H0,X0]
for y,z in [(P0,P1),(P1,P1),(P1,H0),(H0,H0)]:
 for t in range(min(y[1],z[1])+1):
  assert target(10+y[0]+z[0]-6,y[1]+z[1]-t)
assert target(10+5+5-4,0)
for k in (9,10):
 base=set(range(k)); M=[]
 for u in range(k):
  allowed=base-{u,(u-1)%10,(u+1)%10}
  p=max(size for size in range(len(allowed)+1) for I in combinations(allowed,size)
        if all((i+1)%10 not in I for i in I))
  M.append(k-1-p)
 assert sum(M)>4*k
 print('X0 rim degree demands at',k,M,'sum',sum(M))
print('Natural-max10 arithmetic controls passed')
