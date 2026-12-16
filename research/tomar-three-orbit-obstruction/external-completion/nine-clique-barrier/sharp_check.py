from sys import argv
from wallis_check import assert_srg, exact, fixture, flags, lookup

def anchors(n, u, v):
    assert v not in n[u]
    cand = sorted(set(range(117)) - {u, v} - n[u] - n[v])
    def go(xs, d, taken):
        if d == 0:
            yield taken
        if d == 0 or len(xs)<d: return
        for i,x in enumerate(xs[:len(xs)-d+1]):
            yield from go([y for y in xs[i+1:] if y not in n[x]], d-1, taken+(x,))
    return list(go(cand,7,(u,v)))

f=flags[0]
for name,data,u,v,w,z in [('flip',fixture([f]),1,39,48,4),('shift',fixture(shift=[f]),0,12,21,1)]:
    A=lookup(data)
    n=assert_srg(A)
    X=exact(A)
    expected=9 if name=='flip' else 0
    assert len(X)==expected
    assert all(any(a==b for a,b in zip(x,y)) for x in X for y in X)
    C,D=anchors(n,u,v),anchors(n,u,w)
    assert len(C)==len(D)==4
    assert all(z in x and w not in x for x in C)
    assert all(z in x for x in D)
    if len(argv)==1:
        print(name,'K13 cliques',len(X),'each pair intersect',True)
        print('anchors',u,v,w,'their class counts',len(C),len(D),'common obstruction',z)
    if argv[1:]==[name]:
        for a in range(117): print(''.join('1' if b in n[a] else '0' for b in range(117)))
