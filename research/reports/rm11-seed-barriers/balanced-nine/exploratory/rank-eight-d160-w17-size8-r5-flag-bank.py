#!/usr/bin/env python3
"""Read signed rank-five eight-site orbit representatives; emit necessary phase flags."""
from pathlib import Path
import sys
src=Path(__file__).with_name('rank-eight-d160-w19-high-hulls.py').read_text()
exec(src.split('for k in (12,14,16,18):')[0])
for line in sys.stdin:
    w,x,y,s,t=map(int,line.split())
    a=[((-6+2*z.bit_count()-s*(-1)**((z&x).bit_count()%2)-t*(-1)**((z&y).bit_count()%2)+130)%3)-1 for z in range(32)]
    assert 4*sum(u!=0 for u in a)==w
    A=[4*v for v in H(a)]+[0]*96
    Z=(128-w+4*max(map(abs,H([int(u==0) for u in a])[1:])))//2
    for k in (12,14,16):
        for b in (0,1):
            if dp(k,constxor(k,A,[b]*32+[0]*96)):
                maxp=max((p for p in range(18-k) if min(Z,2*Z+w-64-k+min(k,p))>=2*k+2*(w-103)//3+4*p),default=-1)
                if maxp>=0:
                    print(k,w,b,maxp,x,y,s,t)
