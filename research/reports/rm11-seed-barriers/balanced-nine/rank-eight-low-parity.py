from itertools import combinations
# Check quartic extraction for a canonical quadratic. The proof
# works for any coefficients in the exact Walsh degree classes.
Q=(3,12,48,192)
def mul(f,g):
    r={}
    for i,a in f.items():
        for j,b in g.items():r[i|j]=(r.get(i|j,0)+a*b)%16
    return {i:a for i,a in r.items() if a}
def plus(f,g):
    r=dict(f)
    for i,a in g.items():r[i]=(r.get(i,0)+a)%16
    return {i:a for i,a in r.items() if a}
sign={0:1}
for k in Q:sign=mul(sign,{0:1,k:-2})
mask=3|12
for t in range(0,16,2):
    C={0:t,**{q:4*(t//2%2) for q in Q}}
    assert mul(sign,C).get(mask,0)==4*t%16
    # Span of all additional allowed even degree classes.
    for k in range(1,256):
        d=k.bit_count()
        if d>3:continue
        c=4 if d==1 else 8
        assert mul(sign,plus(C,{k:c})).get(mask,0)==4*t%16
    for eps in (-1,1):
        assert mul(sign,{0:10*eps}).get(mask,0)==8
print('Walsh degree classes give t = 2 mod 4 and odd m')
