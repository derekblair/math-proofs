from fractions import Fraction as F
d=F(6159,20000)
w=F(9,4)
b=F(2001258,1000000)
g=(2*w/(w+1),1+(w-1)*d,b*(1-d))
assert g[1]==F(13849375,10000000)
assert g[2]==F(13849705989,10000000000)
assert max(g)<F(1385,1000)
print('listing, light and heavy exponents:', *(str(x) for x in g))
