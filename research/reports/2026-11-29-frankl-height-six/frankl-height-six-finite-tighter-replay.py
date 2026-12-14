from fractions import Fraction as F
n=3*10**15
r0=5*10**7
assert r0*r0<n
assert F(6000*100000,11)**2 <= n
assert F(41**3,6000)<12
assert F(2000,99)+F(600,r0)<F(2021,100)
assert F(2021,100)**3/F(999,1000)**2<8400
assert n>F(2*41,6000*r0)*1000*n
assert (1-F(41,6000*r0))*(1-F(41,6000*r0)-F(1,n))>F(999,1000)
assert F(41,6000**2)<F(1,1000)
assert F(7,5)**2<F(198,100)
K=F(11,100000); T=F(11,600); d=F(1,165); E=F(221,1000)
assert K/(T-K)<d
assert 70*T-2415*K>1
assert 2*3*F(2001,1000)*T<E
assert 1+2*E+40*d+F(2,n)<2
assert (F(2,n)+40*K)/(1-E)<F(1,100)
assert K+F(1,n)<F(1101,10000000)
gaps=[]
for m in range(3,70):
    lo=(2-F(1,10**6))*(m*m*(1-d)**2/4-m*(1-d)/2)
    up=F(m*(m-1),2)*(1+F(1101,10000000))-(m-1)*max(1-E,m*T)
    assert lo>up
    gaps.append(((lo-up)/m,m))
print({"checked_plane_counts":len(gaps),"minimum_normalized_gap":str(min(gaps)[0]),"at":min(gaps)[1]})
