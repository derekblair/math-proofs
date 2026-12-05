"""Pointwise abstract/physical check for every gauge state and support-stabilizing relabeling."""
from distinct import skeletons,machinery,physical_move
checks=0; swapped=0
for S,H in skeletons(False):
    D,expand,abstract,extract=machinery(S,0)
    for z in D:
        F=expand(z)
        assert extract(F)==z
        for p,swap in H:
            assert extract(tuple(physical_move(c,p)for c in F))==abstract(z,p,swap)
            checks+=1;swapped+=swap
print('pointwise transport comparisons',checks,'support exchanges',swapped)
assert checks>0 and swapped==0
