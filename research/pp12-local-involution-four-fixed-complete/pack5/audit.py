import sys
lo,hi=map(int,sys.argv[1:3]);rows=[]
for raw in open(sys.argv[3]):
    x=tuple(map(int,raw.split()))
    assert len(x)==12
    i,tag,d0,d1,d2,d3,a,b,l,w,t,u=x
    assert tag==5
    ds=[d0,d1,d2,d3]
    assert min(l,w,t,u)>=0
    if 0 in ds:
        j=ds.index(0)
        assert min(ds[:j],default=1)>0 and all(d==-1 for d in ds[j+1:])
        assert (a,b,l,w,t,u)==(4+2*j,-1,0,0,0,0)
    else:
        rank=sorted((q,4+2*j)for j,q in enumerate(ds))
        assert rank[0][0]>0 and (a,b)==(rank[0][1],rank[1][1])
        assert l<=rank[0][0]**2 and w>=t
    rows.append(x)
assert [x[0]for x in rows]==list(range(lo,hi))
P=sum(x[2]**2 for x in rows)
M=sum(x[2+(x[6]-4)//2]**2 for x in rows)
res=[sum(x[k]for x in rows)for k in range(8,12)]
print('range',lo,hi,'count',len(rows),'original pairs',P,'minimal pairs',M,'links / walks / triangles / quartets',res,
      'empty',sum(0 in x[2:6]for x in rows),'peak',max(max(x[2:6])for x in rows))
for x in rows:
    if x[11]:print('residual',*x)
