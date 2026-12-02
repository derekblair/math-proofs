"""Verify all padding/marker comparisons using integers; scout data are untrusted."""
from math import comb
from pathlib import Path
import hashlib
import sys

A=5725
L=2**25
M=2848
K=49
SCALE=2**100
CUT=2**16

# Coordinate rank r counts all a old vertices before first padding vertex.
# A uniform shuffle makes first (r+j-1) slots a hypergeometric sample.
def signed_interval(j,r):
    T=L+M
    k=r+j-1
    bottom=max(0,k-L)
    top=min(M,k)
    mode=(M+1)*(k+1)//(T+2)
    assert bottom <= mode <= top
    pivot=SCALE if mode>=j else -SCALE
    lo=hi=pivot

    # Unnormalized weights are anchored at h_mode=1. In each direction
    # ratios are nonincreasing from the mode, and no ratio exceeds one.
    for up in (False,True):
        wlo=whi=SCALE
        for i in (range(mode,top) if up else range(mode,bottom,-1)):
            if up:
                a=(k-i)*(M-i)
                b=(i+1)*(L-k+i+1)
                target=i+1
                rest=top-target
            else:
                a=i*(L-k+i)
                b=(k-i+1)*(M-i+1)
                target=i-1
                rest=target-bottom
            assert 0<a<=b
            wlo=wlo*a//b
            whi=(whi*a+b-1)//b
            if target>=j:
                lo+=wlo
                hi+=whi
            else:
                lo-=whi
                hi-=wlo
            if whi<=CUT:
                lo-=rest*whi
                hi+=rest*whi
                break
    return lo,hi

def thresholds(path):
    data=Path(path).read_bytes()
    ranks=list(map(int,data.split()))
    assert len(ranks)==M
    assert A<ranks[0] and ranks[-1]+1<=L
    assert all(u<v for u,v in zip(ranks,ranks[1:]))
    smallest=None
    for j,r in enumerate(ranks,1):
        _,hi=signed_interval(j,r)
        lo,_=signed_interval(j,r+1)
        m=min(lo,-hi)
        # All mode-relative masses <=1. Dividing the signed sum by
        # at most M+1 proves the probability margin about 1/2 is this:
        assert m*10**13>2*(M+1)*SCALE,(j,r,m)
        smallest=m if smallest is None else min(smallest,m)
    assert 100*A*M < 49*L
    assert 10**24*comb(A+K-1,K)*M**K < L**K
    return {
        'ranks_sha256':hashlib.sha256(data).hexdigest(),
        'exact_endpoints':2*M,
        'least_certified_margin_lower_bound':
            f'{smallest}/{2*(M+1)*SCALE}',
        'all_padding_markers_margin_over':'1/10^13',
        'probability_of_changing_constraints_below':'1/10^24',
        'total_vertices':L+M,
    }

if __name__=='__main__':
    print(thresholds(sys.argv[1]))
