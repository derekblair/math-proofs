"""Independent rare-majority profile and its one clade of ordinary leaves."""
from pendant_proof import P, cases, signs, exceptional_controls
from functools import cache
import sys

@cache
def ordinary_n(t):
    return int(t==0) if isinstance(t,int) else sum(map(ordinary_n,t))

@cache
def subcount(t):
    if isinstance(t,int):return {1} if t==0 else set()
    a,b=t
    return (subcount(a)|subcount(b))|({ordinary_n(t)} if signs(t)=={0} else set())

def run():
    ct=0
    for n in range(1,7):
        for t in cases(n):
            R=tuple(P(t,h) for h in (1,2,3))
            if tuple(frozenset(range(4))-{h} for h in (1,2,3))!=R:continue
            assert ordinary_n(t) in subcount(t)
            assert all(P((t,s),h)==frozenset(range(4))
                       for s in (0,(0,0)) for h in (1,2,3))
            ct+=1
    print('independent literal rare-majority clade and ordinary sister completion',ct)
    assert ct>100

if __name__=='__main__':
    run()
    print('all-short ordinary m-only verified counts',exceptional_controls(sys.argv[1:]))
