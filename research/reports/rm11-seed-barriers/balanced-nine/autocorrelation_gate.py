from itertools import product
from random import Random

def H(vals):
    a = vals.copy()
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for j in range(i, i+step):
                x,y = a[j],a[j+step]
                a[j],a[j+step] = x+y,x-y
        step *= 2
    return a

def cut_gate(space_abs, walsh_abs):
    """Necessary, not sufficient. Uses exact squared Walsh transform."""
    n = len(space_abs)
    assert n == len(walsh_abs) and n and not n & (n-1)
    acn = H([x*x for x in walsh_abs])
    if acn[0] != n*sum(x*x for x in space_abs):
        return 'energy'
    eq = {}
    inconsistent = False
    for t in range(1,n):
        if acn[t] % n:
            return 'fractional'
        got = acn[t]//n
        upper = 0
        bits = 0
        for x in range(n):
            y = x^t
            if x >= y:
                continue
            w = space_abs[x]*space_abs[y]
            upper += 2*w
            if w & 1:
                bits ^= (1<<x) ^ (1<<y)
        if abs(got) > upper or (upper-got)%4:
            return 'pair bound/congruence'
        rhs = (upper-got)//4 & 1
        while bits:
            pivot = bits.bit_length()
            if pivot not in eq:
                eq[pivot] = (bits,rhs)
                break
            b,r = eq[pivot]
            bits ^= b
            rhs ^= r
        else:
            if rhs:
                inconsistent = True
    return "joint parity" if inconsistent else "pass"

def audit():
    counts = {}
    for v in product(range(-1,2), repeat=8):
        assert cut_gate(list(map(abs,v)), list(map(abs,H(list(v)))))=='pass'
    rng=Random(1518)
    for i in range(2000):
        a=[rng.randrange(-2,3) if rng.randrange(2) else 0 for _ in range(128)]
        v=list(map(abs,a))
        h=list(map(abs,H(a)))
        assert cut_gate(v,h)=='pass'
        x,y=rng.sample(range(128),2)
        h[x],h[y]=h[y],h[x]
        k=cut_gate(v,h)
        counts[k]=counts.get(k,0)+1
    # D originally has 16 values equal to 2 on the annihilator of the 3-flat.
    # Move one 2: parity and energy unchanged, but a difference already fails.
    S=[int(x<8) for x in range(128)]
    a=[8 if y%8==0 else 0 for y in range(128)]
    assert a==H(S)
    a[0],a[1]=a[1],a[0]
    assert all(x%8==0 for x in a) and sum(x*x for x in a)==128*8
    assert cut_gate(S,a)=='pair bound/congruence'
    print('Valid controls 8561; energy-preserving swaps',counts)
if __name__=='__main__':
    audit()
