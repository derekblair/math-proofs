def H(v, n):
    return [sum(u * (-1)**((x & a).bit_count() % 2)
                for x, u in enumerate(v)) for a in range(1 << n)]

W = H([((8 - 2*x.bit_count() + 1) % 3) - 1 for x in range(128)], 7)
values = (-1, -1, 3, 3, -9, -9, 27, 27)
assert all(v == values[a.bit_count()] for a, v in enumerate(W))
for w in (0, 2):
    pairs = [(b,s) for b in (12,-4,-20,-36) for s in range(-w,w+1,2)]
    assert all(b+3*s for b,s in pairs)
    assert {(b,s) for b,s in pairs if abs(b+3*s)==6} == ({(12,-2)} if w else set())
    assert 54-3*w>36+3*w
assert (128 - 32//2)//2 == 56 < 64
assert sum((9+(1<<j)-1)//(1<<j) for j in range(9))==24>23
print("Half-row integer spectra, correction bounds, and Griesmer sum passed.")
