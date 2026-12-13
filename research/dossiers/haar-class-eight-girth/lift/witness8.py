#!/usr/bin/env python3
"""Dense independent checks of the literal class-eight Haar witnesses."""
from math import comb

P, N = 251, 9
LAST = 21
PORTS = "1021020210201012010121021020210212012020120210102101012012020120"
WEIGHTS = (3,5,11,17,37,67,101,LAST)
I = tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(N))%P
                       for j in range(N)) for i in range(N))
def inv(a):
    d=tuple(tuple((a[i][j]-I[i][j])%P for j in range(N)) for i in range(N))
    acc=I; t=I
    for j in range(1,N):
        t=mul(t,d)
        acc=tuple(tuple((acc[i][k]+(-1)**j*t[i][k])%P
                        for k in range(N)) for i in range(N))
    assert mul(a,acc)==mul(acc,a)==I
    return acc
def gen(w):
    return tuple(tuple(I[i][j]+(w[i] if j==i+1 else 0)
                       for j in range(N)) for i in range(N))
def walk(w):
    x=I; seq=[(0,x)]
    for j,c in enumerate(map(int,w)):
        x=mul(x,gp[j%2][c])
        seq.append(((j+1)%2,x))
    return seq
def verify_cycle(w):
    seq=walk(w)
    assert seq[-1]==seq[0] and len(set(seq[:-1]))==len(w)
    assert all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    print("C"+str(len(w)),w)
def check(param,ports):
    global gp
    a,b=gen((1,)*8),gen(WEIGHTS[:7]+(param,))
    g=(I,a,b)
    gp=(g,tuple(map(inv,g)))
    assert len(ports)==64
    verify_cycle(ports)
    v=b
    for _ in range(7):
        v=mul(mul(mul(a,v),inv(a)),inv(v))
    entries=[(i,j,v[i][j]) for i in range(N) for j in range(i+1,N) if v[i][j]]
    expected=sum((-1)**(7-i)*comb(7,i)*x for i,x in enumerate(WEIGHTS[:7]+(param,)))%P
    assert entries==[(0,8,expected)] and expected
    print("parameter",param,"exact class eight",entries)
if __name__=="__main__":
    import sys
    if len(sys.argv)==1:
        check(LAST,PORTS)
    else:
        rows=[line.split() for line in open(sys.argv[1])]
        assert len(rows)==24 and len({int(r) for r,w in rows})==24
        for r,w in rows:
            r=int(r)
            assert 0<=r<P and r not in {176,199,232,248}
            check(r,w)
