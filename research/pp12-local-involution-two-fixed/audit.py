#!/usr/bin/env python3
import sys
lo,hi=map(int,sys.argv[1:3])
rows=[]
for line in open(sys.argv[3]):
    z=tuple(map(int,line.split()))
    assert len(z)==12
    i,*d,a,b,l,w,t,u=z
    rank=sorted((x,2*j)for j,x in enumerate(d))
    assert (a,b)==(rank[0][1],rank[1][1])
    assert min(z)>=0 and w>=t and l<=rank[0][0]**2
    rows.append(z)
assert [x[0]for x in rows]==list(range(lo,hi))
p0=sum(x[1]**2 for x in rows)
pn=sum(x[1+x[6]//2]**2 for x in rows)
tot=[sum(x[col]for x in rows)for col in range(8,12)]
print('range',lo,hi,'count',len(rows),'original pairs',p0,'minimal pairs',pn,
      'links / walks / triangles / quartets',tot,
      'empty',sum(min(x[1:6])==0 for x in rows),'peak',max(max(x[1:6])for x in rows))
for x in rows:
    if x[11]:print('residual',*x)
