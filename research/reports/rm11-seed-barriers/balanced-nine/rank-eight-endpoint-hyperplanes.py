from itertools import combinations, product

def H(spectrum, r):
    return tuple(sum(c * (-1)**((a & x).bit_count() % 2)
                     for a, c in spectrum.items()) % 3
                 for x in range(1 << r))

def weights(n, r):
    # Any affine spanning support can send a basis to 0,e_i.
    # Multiplying by a global sign and a character sets all its signs to +.
    basis = {0, *(1 << i for i in range(r))}
    return {sum(bool(x) for x in H(dict.fromkeys(basis, 1)
                                   | dict(zip(extra, signs)), r))
            for extra in combinations(set(range(1 << r)) - basis, n-r-1)
            for signs in product((-1,1), repeat=n-r-1)}

for (s,r), expected in {
    (2,1):{1}, (3,2):{3}, (4,2):{1,4}, (4,3):{5},
    (5,3):{4,7}, (5,4):{11}, (6,3):{3,6},
    (6,4):{6,9,12,15}, (6,5):{21}
}.items():
    assert weights(s,r) == expected, (s,r)

assert {x for x,v in enumerate(H({0:1,1:1,2:1,4:1,8:1,16:1},5))
        if not v} == {0} | {x for x in range(32) if x.bit_count() == 3}
for k in range(6, 20, 2):
    assert {j % 2 for j in range(k+1) if (k-2*j)%3 == 0} == {0,1}
print("Exact small affine normal forms and circuit sign conditions passed.")

for delta in range(7,10):
    length = 19-delta
    dimension = 8
    assert (delta+1)//2 >= 4
    assert 2*length > 1 << (length-dimension)
print("All three binary residual lengths are impossible.")
