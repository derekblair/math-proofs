"""Exact small finite checks only; the general proof is in PROOF.md."""
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter

def check_cert(holders, cap, demand, x, y):
    z = [max(0, sum(y[i] for i in e)-1) for e in holders]
    assert all(0<=u<=c for u,c in zip(x,cap))
    assert all(sum(u for e,u in zip(holders,x) if i in e)>=d for i,d in enumerate(demand))
    assert sum(x)==sum(yi*di for yi,di in zip(y,demand))-sum(zi*ci for zi,ci in zip(z,cap))

check_cert([(0,1),(0,2),(1,2)], [1]*3,[2]*3,[1]*3,[F(1,2)]*3)
check_cert([(0,1),(0,2),(1,2),(3,)], [1,1,1,2],[2]*4,[1,1,1,2],[F(1,2)]*3+[1])
# Strictly capacity-driven bound: any two recipients can share a common
# one-word pad but a second word must be wrapped separately for each.
check_cert([(0,1),(0,),(1,)], [1,3,3],[2]*2,[1]*3,[1,1])
print("exact rational dual/primal certificates: 3")

pairs=[(0,1),(0,2),(1,2)]
def enc(w,p): return (w[0]^p[0],w[1]^p[1],w[0]^w[1]^p[2])
bits=lambda n: product(range(2),repeat=n)
for w in bits(2):
    assert Counter(enc(w,p) for p in bits(3)) == Counter(bits(3))
    for p in bits(3):
        c=enc(w,p)
        for i in range(3):
            seen=[j for j,e in enumerate(pairs) if i in e]
            matches=[u for u in bits(2) if all(enc(u,p)[j]==c[j] for j in seen)]
            assert matches==[w]
print("pair cover: 4 equal header laws; 96 exact recipient decodings")

def run(hidden,p):
    first=enc(((0,1),(1,0))[hidden],p[:3])
    # History chooses second roster AB or AC and the pair independently of hidden.
    group=first[0]
    proposal=((first[1],first[2]),(first[2]^1,first[1]^1))
    a,b=proposal[hidden]
    # Independently reserved pair blocks after first release, which consumed
    # one separate block in each pair group. Second issue is pair-confidential.
    block=p[3+2*group:5+2*group]
    second=(a^block[0],b^block[1])
    return first,group,second
cnt=[Counter(run(b,p) for p in bits(7)) for b in range(2)]
assert cnt[0]==cnt[1] and len(cnt[0])==32 and set(cnt[0].values())=={4}
print("adaptive two-call experiment: 256 runs, 32 equiprobable transcript types/world")
