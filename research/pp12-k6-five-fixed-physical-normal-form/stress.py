"""Pointwise independent action test on every normalized state in pilot supports."""
from support_census import rows,PERMS
from skeleton_census import run
from physical_f5 import engine,physical
from collections import Counter

stats=Counter()
for i in (13,14,150):
    t,_,v=rows[i]
    assert v[0]=='viable'
    _,roster=run(t)
    for S,h in roster:
        for root in (0,2):
            D,H,k,expand,extract,abstract=engine(t,S,root)
            for z in sorted(D):
                F=expand(z)
                assert extract(F)==z
                for j in H:
                    assert extract(tuple(physical(PERMS[j],M)for M in F))==abstract(z,j)
                    stats[i,root]+=1
for (i,r),n in sorted(stats.items()):
    assert n>0
    print('support',i,'star-root',r,'pointwise action comparisons',n)
print('total',sum(stats.values()))
