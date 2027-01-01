from fractions import Fraction
for r,h,E,rc,expected in [(57,12,299,50,8),(49,11,237,42,5)]:
    delta= r-rc
    assert delta==7
    m=2*E-r*(h-1)//2
    K=(r*(h-1)-2*m)/(h-5)
    assert int(K)==expected
    assert Fraction(2*expected,3)<2*delta-8==6
    print(r,h,m,expected,2*delta-8)
for d in range(2,13):
    r=2 if d<=4 else 1 if d<=6 else 0
    if d>=3: assert d+2*r>=7
    if d in {4,6,8,9,10,11,12}: assert d+2*r>=8
assert 4+4*9-4*3+2==30
print('Two-anchor piecewise bounds and square budget verified.')
