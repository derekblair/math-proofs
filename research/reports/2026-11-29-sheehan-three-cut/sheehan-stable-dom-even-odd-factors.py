"""Exact even-order 4-edge-connected obstruction, with odd green factors."""
from itertools import product
from importlib.machinery import SourceFileLoader
from pathlib import Path
P=SourceFileLoader('stable',str(Path(__file__).with_name('sheehan-red-stable-green-domination.py'))).load_module()
ed=P.ed;cyc=P.cyc
C=[0,1,2,3,4,5,12,13,14,15,16,6,7,8,9,10,11,17,18,19,20,21]
H=[0,1,10,9,8,7,6,16,15,14,13,12,5,4,3,2,11,17,18,19,20,21]
F=[(8,0,3,6),(1,10,4,7),(9,2,11,5),(12,18,20,16,17),(15,19,14,21,13)]
def insert(C,e,v):
    i=next(i for i,x in enumerate(C) if ed(x,C[(i+1)%len(C)])==e)
    return C[:i+1]+[v]+C[i+1:]
def verify(C,H,F):
    n=len(C);R=cyc(C);Q=cyc(H);B=frozenset().union(*(cyc(list(P)) for P in F))
    assert len(set(C))==len(set(H))==len(R)==len(Q)==len(B)==n
    assert Q!=R and Q<=R|B and not R&B
    assert sorted(map(len,F))[:3]==[4,4,4] and all(len(P)%2 for P in F[3:])
    masks=[sum(1<<v for v in P) for P in F]
    for i in range(n):
        S=0
        for z in range(n-1):
            S|=1<<C[(i+z)%n]
            assert not all((S&A) in (0,A) for A in masks)
    assert C[:6]==list(range(6))
    i=C.index(6);assert C[i:i+6]==list(range(6,12))
    A=tuple({i for i in range(6) if b>>i&1} for b in range(64) if b.bit_count()==3 and not b&(b<<1))
    assert len(A)==4
    N=[set(P) for P in F[:3]]
    assert all(any(len((S|{6+x for x in T})&P)<2 for P in N) for S,T in product(A,repeat=2))
    return B

B=verify(C,H,F)
conv={v:i for i,v in enumerate(C)}
assert P.select(22,[(conv[a],conv[b]) for a,b in B])==0
e1,e2,e3=(12,13),(14,15),(18,20)
for j in range(1,33):
    a,b=range(len(C),len(C)+2)
    assert len(set(e1+e2+e3))==6 or (e3[1] in e1 and e3[0] not in e1 and not set(e3)&set(e2))
    C=insert(insert(C,e1,a),e2,b)
    H=insert(insert(H,e1,a),e2,b)
    Q=list(F[3]);u,v=e3
    i=Q.index(u)
    if Q[(i+1)%len(Q)]==v:new=[a,b]
    else:
        i=Q.index(v);assert Q[(i+1)%len(Q)]==u;new=[b,a]
    F[3]=tuple(Q[:i+1]+new+Q[i+1:])
    verify(C,H,F)
    e1,e2,e3=ed(12,a),ed(14,b),ed(18,a)
print('33 literal 4-edge-connected even cases with odd green factors, explicit second H, and all 16 rigid maximal patterns blocked')
