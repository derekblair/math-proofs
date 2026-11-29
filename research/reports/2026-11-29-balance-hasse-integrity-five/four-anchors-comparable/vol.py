from itertools import product
from math import comb, factorial
from pathlib import Path
from functools import lru_cache

F=tuple(factorial(i) for i in range(50))
fall=tuple(tuple(F[j+r]//F[j] for r in range(50-j)) for j in range(50))
rad=(9,9,9,9,2,3,5,7)
s=(1,)
for r in rad[:-1]:s+=s[-1]*r,
Q=bytearray(16*1377810)

def mul(v,a,b):
    z=[0]*(len(v)+a+b+1)
    cs=[(-1)**e*comb(b,e) for e in range(b+1)]
    for i,x in enumerate(v):
        if x:
            f=fall[i]
            for e,c in enumerate(cs):
                z[i+a+e+1]+=x*c*f[a+e]
    return tuple(z)

@lru_cache(maxsize=100_000)
def pref(types):
    if not types:return (1,)
    return mul(pref(types[:-1]),*types[-1])

for x in product(*(range(r) for r in rad)):
    k=sum(a*b for a,b in zip(x,s)); pairs=tuple(zip(x[:4],x[4:]))
    value=mul(pref(pairs[:-1]),*pairs[-1])
    num=sum(v*(F[-1]//f) for f,v in zip(F,value))
    assert num>0
    Q[16*k:16*k+16]=((num<<110)//F[-1]).to_bytes(16,'little')
Path('anchor-volume-fp.bin').write_bytes(Q)
print('quantized 1377810 exact volumes')
