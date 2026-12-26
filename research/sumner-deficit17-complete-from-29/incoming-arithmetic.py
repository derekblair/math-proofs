"""Exact independent partition and degree-deficit arithmetic for n=29,30."""
from math import ceil, comb
from fractions import Fraction

def partitions(e, ceiling):
    if e == 0:
        yield ()
    else:
        for k in range(min(ceiling, e), 0, -1):
            for r in partitions(e-k, k):
                yield (k,) + r

def safety(N,m,low):
    return m - (N*m-comb(N,2))//(m-low)
for n, expected in [(29, {(13,(14,)), (14,(15,)), (15,(15,2))}),
                    (30, {(14,(15,))}), (31,set()), (32,set())]:
    d=n-17
    bad=set()
    seen=0
    for e in range(16):
        for x in partitions(e,14):
            if len(x)>d:
                continue
            seen+=1
            sizes=tuple(b+1 for b in x)
            running=0
            for b in sizes:
                running+=b
                if running+b-2 > d+e:
                    bad.add((e,sizes))
    assert bad==expected, (n,bad)
    print(f"n={n}: {seen} exact partitions, centered exceptions {sorted(bad)}")
assert safety(50,25,12)==24 and safety(51,25,12)==25
assert [(N,m,safety(N,m,13)) for N,m in [(52,26),(52,27),(53,26),(53,27),(54,27),(55,27)]]==[(52,26,24),(52,27,22),(53,26,26),(53,27,24),(54,27,26),(55,27,27)]
assert ceil(Fraction(3*(15+3),2)-2)==25
print("Exact order-14 and order-15 score-deficit cases: PASS")
