def hit(d,j):
    return any(2*d-j<=p<=3*d-2*j for p in [4,8,16])
assert all(hit(*a) for a in [(9,3),(9,4),(10,5),(10,6),(10,7),(11,6),
                            (11,7),(11,8),(12,8),(9,5)])
assert -4+2*7==10 and -4+4+2*6==12 and -4+4+2*7==14
assert 7*2+3==17
for S in range(8):
    for R in range(5):
        D=21-4*S-9*R
        C=2+2*S-2*R
        assert not (D>=14 and C>=12)
        assert not (D>=10 and C>=10)
assert -4+2*3+4+2==8 and -4+2*3+6==8
assert -4+2*3+4+6==12 and -4+2*2+12==12
assert (9+2)//2==5 and (6+2)//2==4 and 4+9<16
print('T2 U9 SQUARE-FREE ARITHMETIC PASS')
