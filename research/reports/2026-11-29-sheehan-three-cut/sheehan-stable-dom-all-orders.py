"""Explicit pairs of edge-disjoint Hamiltons violating the transversal criterion."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
A=SourceFileLoader('dom',str(Path(__file__).with_name('sheehan-red-stable-green-domination.py'))).load_module()
Small={
 5:(0,2,4,1,3),
 7:(0,2,4,1,6,3,5),
 8:(0,2,4,1,5,7,3,6),
 9:(0,2,4,1,3,6,8,5,7),
 10:(0,2,4,1,3,5,7,9,6,8),
 11:(9,2,4,0,8,10,1,6,3,5,7),
 12:(11,8,6,3,7,5,10,1,4,0,2,9),
 13:(6,12,10,2,7,0,4,8,11,3,1,5,9),
 14:(2,12,6,13,11,3,10,5,1,8,4,7,9,0),
 15:(2,14,11,9,4,6,8,0,3,1,5,13,7,10,12),
 16:(11,9,13,3,7,10,6,15,1,5,8,2,12,0,14,4),
 17:(0,5,7,1,9,16,13,6,15,10,12,2,14,3,8,11,4),
 18:(10,15,12,7,2,14,16,0,4,9,11,13,17,1,5,8,3,6),
 19:(6,10,13,1,18,11,15,9,12,2,7,4,0,5,8,16,14,3,17),
}
for n,G in Small.items():
    R=A.cyc(tuple(range(n)));F=A.cyc(G)
    assert len(R)==len(F)==n and set(G)==set(range(n)) and not R&F
    assert A.select(n,F)==0
for G in A.factors(6):
    assert A.select(6,frozenset().union(*(A.cyc(C) for C in G)))

def padding(n):
    m,d=divmod(n,5)
    assert m>=4
    a,b,c,w=range(5*m,5*m+4)
    RP,GP=[
       ({},{}),
       ({1:(a,)},{2:(a,)}),
       ({1:(a,),2:(b,)},{1:(b,),2:(a,)}),
       ({1:(a,b),2:(c,)},{1:(c,a),2:(b,)}),
       ({1:(a,b,c,w)},{2:(c,a,w,b)}),
    ][d]
    red=tuple(v for i in range(m) for v in tuple(5*i+j for j in range(5))+RP.get(i,()))
    green=tuple(v for i in range(m) for v in tuple(5*i+j for j in (0,2,4,1,3))+GP.get(i,()))
    assert set(red)==set(green)==set(range(n))
    R,F=A.cyc(red),A.cyc(green)
    assert len(R)==len(F)==n and not R&F
    assert {A.ed(5*(m-1)+4,0),(4,5)}<=R
    assert {A.ed(5*(m-1)+3,0),(3,5)}<=F
    for i in range(m):
        assert A.cyc(tuple(5*i+j for j in range(5)))-{(5*i,5*i+4)}<=R
        assert A.cyc(tuple(5*i+j for j in (0,2,4,1,3)))-{(5*i,5*i+3)}<=F
    return red,green
for n in range(20,181):
    R,F=padding(n)
    if n<=22:
        order={v:j for j,v in enumerate(R)}
        assert A.select(n,[(order[a],order[b]) for a,b in A.cyc(F)])==0
print('14 literal bad orders below 20, all four n6 factors good, and 161 exact padded both-Hamilton constructions')
