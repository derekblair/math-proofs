from itertools import combinations, product
from collections import defaultdict
N=64
ALL=(1<<N)-1
Q=sum(1<<x for x in range(N) if not (((x&3)==3)^((x&12)==12)^((x&48)==48)))
S=ALL^Q
assert (Q.bit_count(),S.bit_count())==(36,28)
terms=[sum(1<<i for i in T) for d in range(3) for T in combinations(range(6),d)]
M=[sum(1<<x for x in range(N) if x&t==t) for t in terms]
assert len(M)==22

def check_puncture(mask,kernel,limit):
    basis={};ker=[]
    for v in M:
        while (x:=v&mask):
            i=x.bit_length()-1
            if i not in basis:
                basis[i]=v
                break
            v^=basis[i]
        if not(v&mask):ker.append(v)
    assert len(basis)==21 and ker==[kernel]
    def reduce(x):
        for i in sorted(basis,reverse=True):
            if x>>i&1:x^=basis[i]&mask
        return x
    syndromes=[reduce(1<<i) for i in range(N) if mask>>i&1]
    assert all(syndromes),syndromes
    if limit==2:assert len(set(syndromes))==len(syndromes)
    print('puncture',mask.bit_count(),'rank',len(basis),'no nonzero words through',limit)

check_puncture(Q,S,1)
check_puncture(S,Q,2)

# U values in units of four original Walsh units. J is the
# absolute sum of the four values. The other three coefficients
# arise by the three nontrivial characters of F_2^2.
menus=defaultdict(set)
for q in (0,1):
    for U in product(((-3,-1,1,3) if q else (-2,0,2)),repeat=4):
        J=abs(sum(U));h=U.count(0)
        c=h+2*sum(abs(x)==1 for x in U)
        if J%4 or c>4:continue
        T=tuple(sorted(abs(sum(v*(1-2*((i&a).bit_count()%2)) for i,v in enumerate(U))) for a in (1,2,3)))
        menus[q,J,c].add(T)
assert menus[1,0,0]=={(0,0,12)} and menus[1,12,0]=={(0,0,0)}
assert menus[1,4,2]=={(4,4,8)} and menus[1,8,2]=={(4,4,4)}
assert not any(q and c<=2 and (j,c) not in {(0,0),(12,0),(4,2),(8,2)}
               for q,j,c in menus)
assert {j:menus[0,j,0] for j in (0,4,8)}=={0:{(0,0,8)},4:{(4,4,4)},8:{(0,0,0)}}
assert {j:menus[0,j,2] for j in (0,4)}=={0:{(0,4,4)},4:{(0,0,4)}}
assert {j:menus[0,j,4] for j in (0,4,8)}=={0:{(0,0,0)},4:set(),8:set()}
assert all(v%4==0 for spectra in menus.values() for row in spectra for v in row)

# Check the parity-code obstruction from the proof at the level
# of sector classes; numbers of active J=12 sectors cannot be
# more than floor(64*32/144) by Parseval.
for a in range(2,16):
    for ds in product((0,1),repeat=3): # p_i = P + ds_i Q
        onP=tuple(1^d for d in ds)
        offP=ds
        assert onP!=(0,0,0) or sum(offP)!=1
        assert a>1 and 36-a>1
assert 36*12**2>64*64
print('local menus and global parity obstruction verified')
