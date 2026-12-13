from fractions import Fraction as F

def f(x):
    return F(str(x))

N=50000
s=f(.979)
root=f(223.6)
h=F(28)
tests=0

def check(v):
    global tests
    assert v, tests
    tests+=1

# High mass, including exact close-cover boundary margins.
check(f(.91)*21-18>1)
check(f(.79)*21-14>1)
check(f(.97)-F(3,21)>f(.827))
check(f(.93)-F(3,21)>f(.787))
check(F(8,1)/(f(.275)*f(.0685)*f(.02))<22000)
check(F(4,1)/(f(.3935)*f(.097))<105)
check(5*f(.99)>2+4*f(.69))
check(2*F(131,31)*F(189,92)*f(2.001)*100<3480)
check(F(3480,N)+3*f(.008)<f(.12))
check(F(3480,N)+2*f(.008)<f(.087))
check(F(3480,N)+f(.008)<f(.079))
check(F(3480,N)+4*f(.008)<1)
check(F(314,1)/(f(.033)*f(.4565)*N)<f(.418))
check(2*f(157)/f(.033)<9520)
check(f(.826)-F(9522,N)>f(.63))
check(f(.033)*f(.63)*N/2>405)
check(f(.63)>f(.435)+F(6,N))
check(f(.7)**4*N/8>11**3)
check(8*f(.119)+21*f(.087)<3)
check(2*10/F(3)-f(.119)/3-2*f(.087)>1)
check(f(.008)-F(3,N)>f(.00793))
check((f(.079)**2/2+f(.079)/(2*N)+F(1,N*N))/(1-2/(f(.00793)*N))<f(.00314))
check(f(.00314)/f(.00793)<f(.396))
check((f(.921)-f(.079)-f(.396))**2>f(.00314))
check(3*f(.396)+f(5.5)*f(.079)<f(1.63))
check(4*f(.396)+7*f(.079)<f(2.15))
check((1-f(.69))*21/2>3)
check((1-f(.69))*21>6)
check(f(.0028)*21*N>2)
check((f(.0028)*21*N-2)**2>8*21*N)
check(f(.69)+F(2,3)*f(.69)**2>1+F(3,2)*f(.0028)+F(1,21*N))

# Low mass and relative rank-three incidence.
check(root**2<N)
check(f(4.71)**2>f(22.1))
check(f(4.71)*root*(1-s)>f(22.1))
check(1+21*(1+1/(f(4.71)*root-1))<f(22.1))
check(f(5.292)**2>h)
check(f(5.292)+1/root<f(5.3))
check(s-(h-s)/34>f(.184))
check(160*f(.184)-F(12720,N)>28)
check(h+F(12561,N)<f(28.252))
check(33+f(28.252)*f(5.3)**3/(f(.90)**3*root)<59)
check(h/(s-f(.90))<355)
check(33+f(28.252)*355**3/(f(.4)**3*N*N)<41)
check(h/(s-f(.4))<49)

def jensen(b,H):
    return (s-2*H/(b*N))**3*N/H**2

check(jensen(f(.9),h)>59)
check(jensen(f(.4),h)>59)
check(F(10*21,9)+5*f(.4)<f(25.34))
check(jensen(f(.02),f(25.34))>62)
check(2*s*N>312**2)
check(F(45*21,44)+F(45,2)*f(.02)<22)
check(312*s/22>f(13.8))
check(s**3*(s-f(.02))*N*(1-1/f(13.8))*(1-2/f(13.8))>32**3)

# Plane ceiling and refined rank-four propagation.
t=2*N-1
check(f(.009)*t>2)
check((f(.009)*t-2)**2>8*t)
check(f(.70)+F(2,3)*f(.70)**2>1+F(3,2)*f(.009)+F(1,t))
check(F(3,2)*f(.70)>1+f(.009))
check(f(4.71)/root<f(.02107))
check(1-f(.02107)/(f(.096)-f(.02107))>f(.70))
check((f(.7502)*N+1)/t<f(.3752))
check((2-f(.3752))/(1-f(.3752))<f(2.601))
check(f(.096)*f(2.601)<f(.2498))
check(f(.2498)*f(2.001)<F(1,2))
print(f"{tests} exact high/low boundaries passed")
