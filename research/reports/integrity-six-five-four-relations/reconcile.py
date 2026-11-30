from hashlib import sha256
from itertools import zip_longest
from pathlib import Path
import re

EXPECTED = {
 "star4": (27760450,27759853,597),
 "kfork": (3471642,3359302,112340),
 "starext": (10812377,10286720,525657),
 "chainpair": (512118,446786,65332),
 "square": (4456220,4170382,285838),
 "path5": (2911148,2874014,37134),
}
for s,(gen,hit,lit) in EXPECTED.items():
    g = Path('cut-gen-'+s+'.txt').read_text().splitlines()
    masks = list(map(int,Path(s+'-orbit-masks.txt').read_text().splitlines()))
    got = set()
    count = 0
    for line in g:
        p=line.split()
        assert p[0]==s
        got.add((int(p[4]),int(p[6]),int(p[2])))
        count += int(p[12])
    assert len(got)==len(g)
    assert got=={(m,flip,k) for m in masks for flip in (0,1) for k in range(9)}
    assert count==gen
    log=Path('cut-eval-'+s+'.txt').read_text()
    assert tuple(map(int,re.search(r'rows (\d+) balanced-anchor (\d+) unresolved (\d+)',log).groups()))==(gen,hit,lit)
    n=nmax=0
    with Path('cut-unresolved-'+s+'.txt').open() as a, Path('witnesses-'+s+'.txt').open() as b:
        for u,w in zip_longest(a,b):
            assert u is not None and w is not None
            sh,*values=w.split()
            A,B,M,N,Z,i,j,P=map(int,values)
            assert sh==s and tuple(map(int,u.split()))==(A,B,M)
            assert N==5+A.bit_count()+B.bit_count()+M.bit_count() and 0<=i<j<N
            assert Z>0 and Z<=3*P<=2*Z
            n+=1
            nmax=max(nmax,N)
    assert n==lit
    print(s,len(masks),'middle orbits;',gen,'rows;',hit,'anchor passes;',lit,'literal passes; max literal order',nmax)
