from fractions import Fraction as F
from sys import set_int_max_str_digits
set_int_max_str_digits(0)
beta=F(7829,8000);d=1-beta
E=F(3816,1000); K=F(1770,1000)
p=F(72,125);sig=F(24,125)
def log_lt(a,b,c):
    u,v=F(c).as_integer_ratio()
    assert pow(a,v)<pow(b,v)*pow(2,u)
assert F(40735,41625)<beta
assert (2-d*E)/10<sig
assert 8753**8000 * 2**1539 > 10000**8000
assert 2117**25 * 2**81 > 20000**25
log_lt(177,160,F(1457,10000))
log_lt(160,17,F(647,200))
log_lt(13753,5000,F(73,50))
log_lt(22117,20000,F(3629,25000))
fact=2*F(1457,10000)+sig*F(647,200)-d*(2-sig)
direct=F(73,25)
main=2*p-2*F(3629,25000)+d*E*(1-p)
for s in [K-fact,E-direct,main]:
    assert s>=F(112,125)
assert 197036**41586 > 100000**41586 * 2**40690
print('exact rational savings lower bounds',K-fact,E-direct,main)
print('strict 1.97036 target checked by integer powers.')
