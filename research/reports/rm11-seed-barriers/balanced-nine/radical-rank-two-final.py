"""Exact final zero-plane obstruction on the two signed defect templates."""
from itertools import combinations

ROWS=((19,21,25,35,37,41,67,69),(19,37,56,62,73,84,94,103))

def unpack(rows):
    X=(0,)+(tuple(1<<i for i in range(8)))+tuple(
        sum((row>>j&1)<<i for i,row in enumerate(rows)) for j in range(7))
    assert len(set(X))==16
    return X,15<<9

def parity(x):
    return x.bit_count()&1

def signed_inverse(X,s,z):
    y=sum(1-2*(parity(x&z)^(s>>i&1)) for i,x in enumerate(X))
    return (y+1)%3-1

def spectra(rows):
    X,s=unpack(rows)
    h=tuple(signed_inverse(X,s,z) for z in range(256))
    G=tuple(sum(v*(1-2*parity(x&z)) for z,v in enumerate(h)) for x in range(256))
    assert set(map(abs,G))=={4,12}
    return h,G

def reject_direct(h,G):
    # H(e)(x) has sign (-1)^(a dot x) times a constant on each
    # coset. If the high-frequency signs after removing that factor
    # are mixed in a coset, some value 14 is inevitable there.
    Z=[z for z,v in enumerate(h) if v==0]
    Sz=set(Z)
    high=[(x,1 if v<0 else 2) for x,v in enumerate(G) if abs(v)==12]
    high_by_origin={a:tuple((x,3-s if parity(a&x) else s) for x,s in high) for a in Z}
    from collections import Counter
    histogram=Counter()
    for a,b,c in combinations(Z,3):
        d=a^b^c
        if d<=c or d not in Sz:continue
        masks=[0]*4
        for x,s in high_by_origin[a]:
            idx=parity(x&(a^b))+2*parity(x&(a^c))
            masks[idx]|=s
        histogram[masks.count(3)]+=1
    assert not histogram[0] and not histogram[1],histogram
    return dict(sorted(histogram.items()))

if __name__=='__main__':
    for i,rows in enumerate(ROWS):
        h,G=spectra(rows)
        expected=(32946,32850)[i]
        assert sum(v==0 for v in h)==120
        assert sum(abs(v)==12 for v in G)==240
        histogram=reject_direct(h,G)
        assert histogram=={4:expected},histogram
        print('template',i,':',expected,'zero planes, all four cosets mixed')
