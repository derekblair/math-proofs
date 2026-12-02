from itertools import zip_longest
from pathlib import Path
from audit import RELATIONS
import re
for s in RELATIONS:
    masks=list(map(int,Path(s+'-orbit-masks.txt').read_text().splitlines()))
    got=set()
    total=0
    for l in Path('gen-'+s+'.txt').read_text().splitlines():
        q=l.split()
        assert q[0]==s
        t=(int(q[4]),int(q[6]),int(q[2]))
        assert t not in got
        got.add(t)
        total+=int(q[12])
    assert got=={(m,f,k) for m in masks for f in (0,1) for k in range(9)}
    full, anchors, residual=map(int,re.search(r'rows (\d+) balanced-anchor (\d+) unresolved (\d+)',
                   Path('eval-'+s+'.txt').read_text()).groups())
    assert full==total==anchors+residual
    n=nmax=chains=0
    with Path('unresolved-'+s+'.txt').open() as xx,Path('witnesses-'+s+'.txt').open() as yy:
        for u,w in zip_longest(xx,yy):
            assert u is not None and w is not None
            sh,*vals=w.split()
            a,b,m,N,Z,i,j,P=map(int,vals)
            assert sh==s and tuple(map(int,u.split()))==(a,b,m)
            assert N==5+a.bit_count()+b.bit_count()+m.bit_count()
            if i==j==-1:
                assert s=="s24" and Z==1 and P==0
                chains+=1
            else:
                assert 0<=i<j<N and j>=5 and Z>0 and Z<=3*P<=2*Z
            n+=1
            nmax=max(nmax,N)
    assert n==residual
    print(s,len(masks),'middle orbits;',full,'rows;',anchors,'anchor passes;',residual,'literal rows;',chains,'chains; max literal order',nmax)
