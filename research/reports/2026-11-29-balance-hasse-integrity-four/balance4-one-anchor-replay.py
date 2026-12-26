from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from collections import Counter

def replay(inward, outward):
    # Diamond with anchor x, sibling a, bottom l, top h.
    v = ['l','x','a','h']
    E = [('l','x'),('x','h'),('l','a'),('a','h')]
    if inward:
        v += ['y','z','w']
        E += [('y','z'),('y','w'),('z','x')]
    if outward:
        v += ['Y','Z','W']
        E += [('Z','Y'),('W','Y'),('x','Z')]
    pred={k:{u for u,w in E if w==k} for k in v}
    counts=Counter(); total=0
    def run(prefix,remain):
        nonlocal total
        if not remain:
            total+=1
            counts.update(combinations(prefix,2))
            return
        for k in sorted(remain):
            if pred[k].isdisjoint(remain):
                run(prefix+[k],remain-{k})
    run([],set(v))
    best=max((min(counts[u,w],counts[w,u]),u,w) for u,w in combinations(v,2))
    assert 3*best[0]>=total
    return total,best,Fraction(best[0],total)

for p in (False,True):
    for q in (False,True):
        print(int(p),int(q),replay(p,q))
