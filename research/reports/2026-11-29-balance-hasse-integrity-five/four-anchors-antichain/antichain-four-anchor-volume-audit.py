from functools import lru_cache
from itertools import permutations
from math import factorial
from pathlib import Path
from random import Random

rad=(9,5,3,2,2,3,5,9)
stride=(1,)
for r in rad[:-1]:stride+=stride[-1]*r,
tab=Path('anchor-volume-fp.bin').read_bytes()

def literal_masks(L,H,O):
    n=4
    pre=[0]*4
    for x,y in zip(O,O[1:]):pre[y]|=1<<x
    for s in L:
        pre.append(s);n+=1
    for s in H:
        for a in range(4):
            if s>>a&1:pre[a]|=1<<n
        pre.append(0);n+=1
    V=(1<<n)-1
    @lru_cache(None)
    def cnt(I):
        if I==V:return 1
        return sum(cnt(I|1<<x) for x in range(n) if not I>>x&1 and not pre[x]&~I)
    return n,cnt(0)

def audit():
    g=Random(319071)
    checked=0
    for _ in range(100):
        L=g.sample(range(1,16),g.randrange(5))
        H=g.sample(range(1,16),g.randrange(5))
        for O in permutations(range(4)):
            pos={x:i for i,x in enumerate(O)}
            key=sum(stride[4+max(pos[a] for a in range(4) if s>>a&1)] for s in L)
            key+=sum(stride[min(pos[a] for a in range(4) if s>>a&1)] for s in H)
            raw=int.from_bytes(tab[16*key:16*key+16],'little')
            n,count=literal_masks(L,H,O)
            assert raw==(count<<110)//factorial(n)
            checked+=1
    print('literal exact anchor-order volume checks',checked)
if __name__=='__main__':audit()
