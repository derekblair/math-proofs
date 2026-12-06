from fractions import Fraction as F

def f(x):
    return F(str(x))

N = 80000
h = f(27.2)
s = f(.9834)
sqrt_lb = f(282.8)
T_high = f(20.3)
lf = f(.008)
count = 0

def check(truth):
    global count
    assert truth, count
    count += 1

# Boundary inequalities for the normalized high-mass bridge.
check((1-3*3*F(1,150))*T_high-18 > 1)
check((3*f(.964)-2)*T_high-14 > 1)
check(f(.98)-2*lf-3/T_high > f(.816))
check(8/(f(.272)*f(.063)*lf) < 59000)
check(4/(f(.408)*f(.126)) < 80)
check(5*F(149,150) > 2+4*f(.69))
check(2*F(131,31)*F(189,92)*f(2.001)*150 < 5220)
check(F(5220,N)+3*lf < f(.12))
check(F(5220,N)+2*lf < f(.087))
check(F(5220,N)+lf < f(.079))
check(F(5220,N)+4*lf < 1)
check(F(314,1)/(f(.033)*f(.4565)*N) < f(.261))
check(2*f(157)/f(.033) < 9520)
check(f(.826)-F(9522,N) > f(.70))
check(f(.033)*f(.70)*N/2 > 405)
check(f(.7)**4*N/8 > 13**3)
check(8*f(.119)+21*f(.087) < 3)
check(2*12/F(3)-f(.119)/3-2*f(.087) > 1)
check(lf-F(3,N) > f(.00796))
plane = f(.079)**2/2+f(.079)/(2*N)+F(1,N*N)
check(plane/(1-2/(f(.00796)*N)) < f(.00314))
check(f(.00314)/f(.00796) < f(.395))
check((f(.921)-f(.079)-f(.395))**2 > f(.00314))
check(3*f(.395)+f(5.5)*f(.079) < f(1.62))
check(4*f(.395)+7*f(.079) < f(2.14))
check((1-f(.69))*T_high/2 > 3)
check((1-f(.69))*T_high > 6)
high_t = int(T_high*N)
check(f(.0025)*high_t > 2)
check((f(.0025)*high_t-2)**2 > 8*high_t)
check(f(.69)+F(2,3)*f(.69)**2 > 1+F(3,2)*f(.0025)+F(1,high_t))

# Block triples, after normalizing all coordinates by n.
check(sqrt_lb**2 < N)
check(f(4.7)*sqrt_lb*(1-s) > 22)
check(f(4.7)**2 > 22)
check(1+(1+1/(f(4.7)*sqrt_lb-1))*T_high < 22)
check(F(7,6)*T_high+F(7,2) < h)
check(f(5.216)**2 > h)
check(f(5.216)+1/sqrt_lb < f(5.22))
check(s-(h-s)/79 > f(.651))
check(42*f(.651)-F(861,N) > h)

def jl(b):
    return (s-2*h/(b*N))**3*N/h**2

check(78+41*f(5.22)**3/(f(.92)**2*sqrt_lb) < f(102.4))
check(jl(f(.92)) > f(102.5))
check(h/(s-f(.92)) < 430)
check(78+F(41*430**3,1)/(f(.30)**2*N*N) < 84)
check(jl(f(.30)) > 102)
check(h/(s-f(.30)) < 40)
check(jl(f(.005)) > 65)
check(2*s*N > 75**2)
check(F(75,74)*T_high+F(75,2)*f(.005) < f(20.77))
check(s**4*N/8 > 21**3)

# Low-mass plane cap and final marginal propagation.
lo_t = 2*N-1
check(f(.0071)*lo_t > 2)
check((f(.0071)*lo_t-2)**2 > 8*lo_t)
check(f(.70)+F(2,3)*f(.70)**2 > 1+F(3,2)*f(.0071)+F(1,lo_t))
check(F(3,2)*f(.70) > 1+f(.0071))
check(f(4.7)/sqrt_lb < f(.01662))
check(1-f(.01662)/(f(.08)-f(.01662)) > f(.70))
check(f(.08)*3*f(2.001) < F(1,2))
print(f"{count} exact high/low boundaries passed")
