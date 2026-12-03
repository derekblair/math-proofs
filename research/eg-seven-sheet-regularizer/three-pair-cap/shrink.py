"""Greedy deletion of redundant witnessed rows; each remaining support stays independently verifiable."""
import sys
from verify_three import hard
for l in open(sys.argv[1]):
    f=l.rstrip().split('|')
    D={tuple(map(int,x.split()[1:3])):x for x in f[1:]}
    assert len(D)==len(f)-1
    for x in sorted(tuple(D)):
        q=D.pop(x)
        if not hard(tuple(sorted(D))):D[x]=q
    assert hard(tuple(sorted(D)))
    print('|'.join([f[0],*(D[x] for x in sorted(D))]))
