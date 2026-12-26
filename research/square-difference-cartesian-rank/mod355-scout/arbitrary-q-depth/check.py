from fractions import Fraction as F
def ln_unit(x):
    z=(x-1)/(x+1)
    assert 0<=z<=F(1,3)
    b=2*sum((z**(2*k+1)/F(2*k+1) for k in range(28)),F())
    return b,b+2*z**57/F(57)/(1-z*z)
L2,U2=ln_unit(F(2))
def ln(x):
    x=F(x);k=0
    assert x>=1
    while x>=2:x/=2;k+=1
    a,b=ln_unit(x)
    return a+k*L2,b+k*U2
alpha=F(473797394875551,625000000000000)
t=2*alpha-1
f=F(".024")
f_old=F(".0264983230432418544045862")
f43_upper=1-t*ln(43)[0]/ln(7)[1]
assert f43_upper<F(".002344") and f_old-f>F(".002344")
assert (1-f)*ln(21)[1]+f*ln(F(5,2))[1]<ln(20)[0]
assert t*ln(355)[0]>ln(F("20.7"))[1]
print("chain-43 contribution < .002344; replacement requires power > .024")
print("all weight schedules have low moment < 20 vs required > 20.7")
decay=(1-f)*ln(9)[1]-t*ln(71)[0]
assert decay<0
assert ln(F(5,2))[1]-t*ln(5)[0]+2*decay<0
print("strictly decreasing geometric ratio, already < 1 at 71-depth 2")
