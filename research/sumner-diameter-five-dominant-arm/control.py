#!/usr/bin/env python3
"""Recompute trimmed capacity and repair budgets via literal integer inequalities."""
from itertools import product
count=0
for a,r,b in product(range(1,65),range(3,129),range(1,129)):
    if b>r or 2*a<r+3: continue
    n=a+r+6
    t=next(i for i in range(r+1) if 2*(r+4-i)<=n-1)
    if b<t: continue
    assert t==max(0,(r-a+4)//2)
    mmin=n-1; mmax=2*r+7
    assert mmin-(r+5)>=a
    if mmin<=mmax:
        assert t<=b and 2*(r+4-t)<=mmin
        assert 2*n-3-mmax>=r+5
        for j in range(t):
            occupied_other=1+(r+5-t)+j-1
            assert 2*n-3-mmax>occupied_other
    count+=1
print(f"exact nearest trim and occupied-seat checks: {count}")
