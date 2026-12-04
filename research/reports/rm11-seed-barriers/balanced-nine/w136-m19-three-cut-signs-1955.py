from itertools import product
def H(a):
    return [sum(t*(-1)**((x&y).bit_count()%2) for x,t in enumerate(a))
            for y in range(len(a))]
tr=[((v+1)%3)-1 for v in H((1,1,1,0))]
A=[32*v for v in H(tr)]
assert A==[32,32,32,-96]
palette=(6,-2,-10,-18)
def T_allowed(a):
    values=set()
    for t in range(-27,28):
        if t%4!=2:continue
        for sigma in (-1,1):
            if (sigma*t)%8==6 and any(a==3*t+sigma*b for b in palette):
                values.add(t)
    return values
assert T_allowed(32)=={10,14}
assert T_allowed(-96)=={-26}
inversions=[H([26,-a,-b,-c])[0] for a,b,c in product((10,14),repeat=3)]
assert max(inversions)==-4
print("A=(32,32,32,-96); three positive values 10/14, peak negative -26; all eight fiber counts are negative")
