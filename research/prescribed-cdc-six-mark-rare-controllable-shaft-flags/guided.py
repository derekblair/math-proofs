"""Exact rank-guided rare search; F4 gauge eliminates one ordinary hue."""
from itertools import product,combinations
from mask_gate import constrained_rare

def rank8(tags,H):
    B=[0]*8
    for (a,b),h in zip(tags,H):
        q=((h<<(2*a))^(h<<(2*b)))&255
        while q:
            j=q.bit_length()-1
            if B[j]:q^=B[j]
            else:
                B[j]=q
                break
    return all(B)

def guided(n,edges,tags,rare=None,stop_zero=False):
    """Any returned proper rank8 assignment always allows ordinary correction.

    tags maps every ordinary tag to its pair on ordinary-index labels 0..4.
    At the optional distinguished rare tag, only its two literal alternatives
    are used. Over actual nested rare twigs this is sufficient, not necessity.
    """
    keys=tuple(sorted(tags))
    req=tuple(tags[u] for u in keys)
    mask=0
    for rest in product((1,2,3),repeat=len(keys)-1):
        W=(1,*rest)
        if not rank8(req,W):continue
        mask |= constrained_rare(n,edges,dict(zip(keys,W)),rare)
        # Global hue symmetry preserves rank and makes all nonzero targets
        # equivalent to one another, even though gauge pins first tag to 1.
        if mask & 14: mask |= 14
        if mask==15 or (stop_zero and mask&1):break
    return mask

def examples():
    from controls import tree
    P=list(combinations(range(5),2))
    E=tree(153,10)
    examples=[
        ('isolated two distributed', dict(enumerate(P)), None, ['0101','1010']+['']*15,15),
        ('degree-one literal only', dict(enumerate(P[1:])),9, ['']*17,14),
    ]
    for desc,tags,rare,W,want in examples:
        R=guided(10,[(*e,w) for e,w in zip(E,W)],tags,rare)
        assert R==want,(desc,R,want)
        print(desc,'exact rank-guided palette mask',R)

if __name__=='__main__':examples()
