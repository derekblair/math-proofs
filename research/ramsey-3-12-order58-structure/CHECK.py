from itertools import product
from collections import Counter
L11={46:195,47:209,48:222,49:237}
L10={34:99,35:107,36:117,37:128,38:139,39:151,40:161}
# Neighbour deficiency required for hypothetical parent G under e=319-s.
for s in range(4):
    e=319-s;D=2*s
    for d in (8,9):
        assert 11*d-e+L11[57-d]>D-(11-d)
    assert 110-e+L11[47]==s
    assert e-121==198-s
    print(f's={s} e={e} low palette={2*s} exact induced K_{{{s},{s}}}, isolated-high shadows >= {58-2*s-2*s*(10-s)}')
assert [L10[34+c]-(77+11*c) for c in range(7)]==[22,19,18,18,18,19,18]

def profiles(n,degree_sum,ds):
    if len(ds)==1:
        if degree_sum==n*ds[0]:yield (n,)
        return
    d=ds[0]
    a=max(0,((d+1)*n-degree_sum))
    b=min(n,(ds[-1]*n-degree_sum)//(ds[-1]-d))
    for count in range(a,b+1):
        for rest in profiles(n-count,degree_sum-count*d,ds[1:]):
            yield (count,)+rest

roster=[]
for e in range(195,199):
    seq=[]
    for sizes in profiles(46,2*e,list(range(5,11))):
        slack=sum(z*(e-d*d-L10[45-d]) for z,d in zip(sizes,range(5,11)))
        if slack>=0:seq.append((sizes,slack))
    if e==195:
        assert all(s[:2]==(0,0) for s,_ in seq)
        roster=[(s[2:],t) for s,t in seq]
    print(f'e={e}: {len(seq)} necessary degree profiles')
assert sorted(roster)==sorted([
((0,24,22,0),6),((0,25,20,1),3),((0,26,18,2),0),((1,22,23,0),4),((1,23,21,1),1),((2,20,24,0),2),((3,18,25,0),0)])
print(*sorted(roster),sep='\n')
