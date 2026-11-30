from itertools import combinations, product, permutations
from collections import Counter

def traversed(W,S):
    ready=[]
    work=0
    def go(a,b):
        nonlocal work
        if not (set(range(a,b))&S):
            ready.append((a,b))
        elif b-a>1:
            work+=1
            m=(a+b)//2
            go(a,m);go(m,b)
    go(0,W)
    return ready,work

sets=0
for W in (1,2,4,8,16):
    cap=0
    for k in range(W+1):
        worst_w=0
        for s in combinations(range(W),k):
            S=set(s)
            ready,work=traversed(W,S)
            assert set().union(*(set(range(a,b)) for a,b in ready))==set(range(W))-S
            assert len(ready)==1+work-k
            assert all(a%(b-a)==0 for a,b in ready)
            worst_w=max(work,worst_w)
            cap=max(cap,len(ready))
            sets+=1
        assert worst_w==sum(min(1<<i,k) for i in range(W.bit_length()-1))
    assert cap==max(1,W//2)

# Literal cloneability-period count for all positive compositions.
cadence=0
def blocks(A):
    for split in product((0,1),repeat=A-1):
        cuts=[0]+[i+1 for i,x in enumerate(split) if x]+[A]
        yield [j-i for i,j in zip(cuts,cuts[1:])]
for count in range(1,14):
    bymax={}
    for block in blocks(count):
        p=max(block)
        bymax[p]=min(len(block),bymax.get(p,count))
        cadence+=1
    for B in range(1,count+2):
        assert min(m for k,m in bymax.items() if k<=B)==(count+B-1)//B

# Literal uniform group-wrap privacy when an omitted device's pad and
# non-target auxiliary mask are both revealed. Over F2^2; no live KEM.
masks=0
for u in range(1,4):
    L=[Counter(),Counter()]
    for pads in product(range(4),repeat=u):
        for k,candidate,old,adjacent in product(range(4),repeat=4):
            m=tuple(k^z for z in pads)
            L[0][k,m,old,adjacent]+=1
            L[1][candidate,m,old,adjacent]+=1
            masks+=1
    assert L[0]==L[1]

# At an honest intended endpoint, committed eligibility is evaluated
# in the activation order, not the earlier setup order.
orders=0
for steps in permutations(('setup','activation','revoke')):
    if steps.index('setup')>steps.index('activation'):continue
    active=True
    release=False
    for s in steps:
        if s=='revoke':active=False
        if s=='activation':release=active
    assert release==(steps.index('activation')<steps.index('revoke'))
    orders+=1

assert 1024*2304+80*3309==2624016
assert 16*2272+1024*32+96*3309==386784
assert 16*2272+1024*64+32*3309==207776
print(sets,"frontier subsets;",cadence,"cadence compositions;",
      masks,"group-mask ideal tuples;",orders,"eligibility orders")
