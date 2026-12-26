"""Unsigned necessary xors, residues and energy for a 10/21 split."""
from itertools import combinations, product
from collections import Counter

def H(a):
    a=a.copy()
    for j in range((len(a)-1).bit_length()):
        s=1<<j
        for x in range(len(a)):
            if not x&s:
                p,q=a[x],a[x|s];a[x],a[x|s]=p+q,p-q
    return a

def rows(bound,odd):
    a=(-3,1,5)
    b=(-4,0,4) if odd else (-6,-2,2,6)
    return [p for p in product(a,a,a,b) if max(map(abs,H(list(p))))<=bound]

def audit():
    # W of the normalized three 5-point cells have residue +1 mod 4.
    E={}
    for v in range(1,12,2):
        for q in (0,1):
            r=rows(v,q);E[v,q]=max((sum(x*x for x in p) for p in r),default=-10**4)
    print('Combined slice max energy',E,flush=True)
    base=(0,1,2,4,8,16)
    checked=0;reject_count=0;kept=Counter();kept_both=Counter()
    for tail in combinations([x for x in range(32) if x not in base],4):
        S=set(base+tail)
        u=H([int(x in S) for x in range(32)])
        assert u[0]==10 and all(0<=abs(x)<=8 for x in u[1:])
        j=0
        maxs=[0]*32
        for y in range(1,32):
            v=11-abs(u[y])
            p,q=E[v,0],E[v,1]
            maxs[y]=q-p
            j+=p
        possible=sum(j+sum(maxs[y] for y in range(1,32) if (y&x).bit_count()&1)>=561 for x in range(32))
        checked+=1
        if not possible: reject_count+=1
        else: kept[possible]+=1
        if j>=561 and possible: kept_both['xor 0']+=1
    assert checked==14950
    print('basis-normalized 10-point supports',checked,'energy-rejected',reject_count,'remainder by possible even-cell XOR count',dict(sorted(kept.items())),'zero-XOR possible',kept_both['xor 0'])
if __name__=='__main__': audit()
