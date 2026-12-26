#!/usr/bin/env python3
import collections,sys
lo,hi=map(int,sys.argv[1:3])
fn=sys.argv[3]
rows=[]
for line in open(fn):
    z=tuple(map(int,line.split()))
    assert len(z)==9
    i,p,q,r,d,l,w,t,u=z
    assert d in (0,4,8) and (p,q,r)[d//4]==min(p,q,r)
    assert min(z)>=0 and w>=t and l<=(p,q,r)[d//4]**2
    rows.append(z)
assert [x[0]for x in rows]==list(range(lo,hi))
p0=sum(x[1]**2 for x in rows)
pn=sum(x[1+x[4]//4]**2 for x in rows)
tot=[sum(x[col]for x in rows)for col in range(5,9)]
print('range',lo,hi,'count',len(rows),'original pairs',p0,'minimal pairs',pn,
      'links / walks / triangles / quartets',tot,
      'empty',sum(min(x[1:4])==0 for x in rows),'peak',max(max(x[1:4])for x in rows))
for x in rows:
    if x[8]:print('residual',*x)
