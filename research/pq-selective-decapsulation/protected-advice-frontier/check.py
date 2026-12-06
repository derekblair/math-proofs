#!/usr/bin/env python3
"""Exact abstract pads and entropy fixtures. No KEM or service."""
from itertools import product
from collections import Counter
from distance import Field, decoder, full_geometry

def small():
    g=Field(4,7)
    x=(0,1,2);b=(3,);t=2;e=1
    c=Counter(); cw=Counter(); cells={}
    for p in product(range(4),repeat=t):
        f=g.ev(p,x[0]); s=g.ev(p,b[0]);r=tuple(g.ev(p,a) for a in x)
        for pad in range(4):
            w=s^pad
            c[f,p,w]+=1;cw[f,w]+=1
            for y in product(range(4),repeat=len(x)):
                if sum(a!=z for a,z in zip(r,y))>e: continue
                assert decoder(g,x,y,b,(pad^w,),t,e)==p
                key=(f,w,pad,y)
                assert key not in cells or cells[key]==p
                cells[key]=p
    assert set(c.values())=={1} and set(cw.values())=={4}
    # Two independent targets conditional on F=(0,0). With pad reuse the
    # joint public pair reveals a relative field symbol; fresh pads conceal both.
    reused=Counter(); fresh=Counter()
    for u,v in product(range(4),repeat=2):
        for a in range(4):
            reused[u,v,u^a,v^a]+=1
            for b0 in range(4): fresh[u,v,u^a,v^b0]+=1
    assert len(fresh)==4**4 and set(fresh.values())=={1}
    assert len(reused)==4**3 and all(u^v==w^z for u,v,w,z in reused)
    print('GF4 exact two-bit private-state boundary and conditional uniformity;',len(cells),'admissible transcripts; joint fresh/reused controls')

def compromise():
    # A concrete two-symbol toy sketch with 0/1/2 masked coordinates.
    g=Field(8,11);x=(0,1,2,3,4);b=(5,6);e=2;t=3
    for h in range(3):
        fibers=Counter();v=Counter()
        for p in product(range(8),repeat=t):
            f=g.ev(p,x[0]);s=tuple(g.ev(p,a) for a in b)
            for pads in product(range(8),repeat=h):
                w=tuple(a^z for a,z in zip(s,pads+(0,)*(2-h)))
                fibers[f,w]+=1
                v[f,w,p]+=1
        assert set(fibers.values())=={8**h} and set(v.values())=={1}
        assert len(fibers)==8**3
    print('GF8 exact entropy frontier: 0, 1, 2 protected symbols')

if __name__=='__main__':
    small();compromise();full_geometry()
    assert 12*32==384 and 384+1088==1472
    assert 70272+384==70656 and 70272+1472==71744
    print('wire boundaries: 384 pre-shared; 1472 KEM-768 unframed/bootstrap; +29 or +1117 vs fixed-fault sketch')
