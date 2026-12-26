#!/usr/bin/env python3
"""
A sharp FIFO negative control with matched third-order traffic marginals
=======================================================================
For q = 4**d, d >= 1, take two unit-service FIFO links and q pairs of
sources. In the first slot of each q-slot window exactly one source from
each pair sends a packet, and this choice determines its link. Service
occurs after arrivals. All other slots are empty, so every window drains.
The deterministic stream of total arrivals is identical in both ensembles.

Index pairs by x=(u,v) in F_2^(2d). Ensemble A samples the affine word
X_x=a·x+b uniformly. Ensemble B adds the fixed word f(u,v)=u·v modulo 2.
The evaluation vectors (1,x) for any three distinct x are independent:
one cannot cancel because each starts with 1, two cannot cancel because
their x are different, and any sum of three has first coordinate 1.
Thus each subset of at most three distinct bits consists of independent
fair bits, in either ensemble. Indicators for both sources of one pair
are deterministic complements, so their joint laws also match. Draw
windows independently if matching cross-window joint laws is desired.

For K=sum(X), peak backlog after service is max(K,q-K)-1.
In A the two constant words have total probability 1/q; all nonconstant
affine words have weight q/2. In B, writing a=(alpha,beta), the sign sum
over u vanishes unless v=alpha. The sole remaining v contributes
2**d times a sign, so |q-2K|=sqrt(q) in every word. The peak backlog is
q-1 with probability 1/q in A and never in B; in B it is identically
(q+sqrt(q))/2-1. Both extrema are sharp given fair pairwise bits:
E[(K-q/2)**2]=q/4, while the squared deviation on K in {0,q} is q*q/4.
The same second moment implies max |K-q/2| >= sqrt(q)/2.

Replay with python3 research/fifo_matched_third_order.py, tested with
Python 3.12.16. The integer checks cover 680 total windows and 5,681,740
one-, two-, and three-coordinate intersections at q=4,16,64,256; lower
moments plus all-ones intersections determine each full joint law.
No dependencies, measurements, hardware, model run, Lean, or priority
claim. Independent review pending at initial upload. This is a benchmark
control, not a new theorem about limited independence or bent functions.

Motivation: Oh and Lee, SpikeBill §9 and Appendix D,
https://arxiv.org/html/2611.39354v1. Related established methods:
https://arxiv.org/abs/0801.0059 and https://doi.org/10.3934/amc.2024046.
"""
from collections import Counter
from itertools import combinations
def verify(d):
    q=1<<(2*d)
    mask=(1<<d)-1
    cols=[0]*q
    for a in range(q):
        for b in range(2):
            idx=2*a+b
            for x in range(q):
                cols[x] |= (((a & x).bit_count() ^ b)&1)<<idx
    allrows=(1<<(2*q))-1
    shifts=[int(((x & mask) & (x>>d)).bit_count()%2) for x in range(q)]
    shifted=[c ^ (allrows if shift else 0) for c,shift in zip(cols,shifts)]
    for cs in (cols,shifted):
        for p in cs: assert p.bit_count()==q
        for a,b in combinations(cs,2): assert (a&b).bit_count()==q//2
        for a,b,c in combinations(cs,3): assert (a&b&c).bit_count()==q//4
    def hist(cs):
        result=Counter()
        for j in range(2*q):
            k=sum((col>>j)&1 for col in cs)
            result[max(k,q-k)-1]+=1
        return dict(result)
    assert hist(cols)=={q-1:2,q//2-1:2*q-2}
    assert hist(shifted)=={(q+(1<<d))//2-1:2*q}
    return q, 2*q, 2*(q + q*(q-1)//2 + q*(q-1)*(q-2)//6)
if __name__=='__main__':
    for d in range(1,5): print(verify(d))
