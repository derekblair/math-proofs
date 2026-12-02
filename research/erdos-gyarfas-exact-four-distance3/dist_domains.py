from itertools import combinations
from scout3 import D
from opt4_predicate import test4

def domains():
    for tail in combinations(range(3,198),3):
        S=(2,*tail)
        if any(D(x) for x in S) and any(D(x+1) for x in S) and test4(S):
            yield S

if __name__=='__main__':
    rows=list(domains())
    assert len(rows)==766
    for S in rows: print(*S)
