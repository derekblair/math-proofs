"""Exact necessary filter for the pure-cube stream m=a^3 of directional #366."""
from math import isqrt
import argparse


def group_bounds(limit):
    """Yield (3^r b^3, ymax) for disjoint y-ranges."""
    bcap = 0
    while (bcap+1)**3 < limit:
        bcap += 1
    squarefree = [True] * (bcap+1)
    for p in range(2,isqrt(bcap)+1):
        for j in range(p*p,bcap+1,p*p):
            squarefree[j] = False
    power = 1
    while power < limit:
        for b in range(1,bcap+1):
            a = power*b**3
            if a >= limit:
                break
            if not squarefree[b] or b%3 == 0:
                continue
            yield a,isqrt((limit-1)//a)
        power *= 3

def candidates(limit):
    """Yield a≥2 such that a−1 stripped of all factors 3 is 2-full."""
    for a,ymax in group_bounds(limit):
        for y in range(1,ymax+1):
            if y%3:
                yield 1+a*y*y


def brute(t):
    while t%3==0:
        t//=3
    p=2
    while p*p <= t:
        if t%p==0:
            if t%(p*p):
                return False
            while t%p==0:
                t//=p
        p+=1
    return t==1


if __name__ == '__main__':
    arg = argparse.ArgumentParser()
    arg.add_argument('limit',type=int)
    arg.add_argument('--count',action='store_true')
    args = arg.parse_args()
    limit=args.limit
    control=100000
    witness=sorted(candidates(control))
    assert witness == [x for x in range(2,control+1) if brute(x-1)]
    total=sum(ymax-ymax//3 for _,ymax in group_bounds(limit))
    if not args.count:
        output = list(candidates(limit))
        assert len(output)==len(set(output))==total
    print('cube multipliers <=',limit,'retained',total,'omitted',limit-1-total)
