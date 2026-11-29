from fractions import Fraction as F

def Q(x):
    return F(str(x))

N=35000
S=Q(.9743)
H=Q(29.05)
T=Q(21.9)
C=Q(5.4)
sl=3782
counters=[0,0]

def check(a,group=0):
    assert a, counters
    counters[group]+=1

# High mass.
check((3*F(67,70)-2)*T-18>1)
check((3*(F(67,70)-Q(.04))-2)*T-14>1)
check(F(67,70)-3/T>Q(.820))
check(F(67,70)-Q(.04)-3/T>Q(.780))
check(F(8,1)/(Q(.273)*Q(.065)*Q(.02))<23000)
check(F(4,1)/(Q(.390)*Q(.090))<114)
check(5*F(69,70)>2+4*Q(.69))
check(2*F(131,31)*F(189,92)*Q(2.001)*70<2435)
check(F(2435,N)+2*Q(.008)<Q(.087))
check(F(2435,N)+Q(.008)<Q(.079))
check(F(2435,N)+3*Q(.008)<Q(.12))
check(F(2435,N)+4*Q(.008)<1)
check(Q(4.01)*(Q(.5435)**2/2+F(1,N)+F(1,N*N))<Q(.60))
check(Q(.087)+F(1,N)+Q(.60)*2/Q(.032)<38)
check(F(76,1)/(Q(.033)*Q(.4565)*N)<Q(.145))
check(Q(.826)-(2+76/Q(.033))/N>Q(.75))
check(Q(.033)*Q(.75)*N/2>405)
check(Q(.7)**4*N/8>10**3)
check(8*Q(.119)+21*Q(.087)<3)
check(2*9/F(3)-Q(.119)/3-2*Q(.087)>1)
check(Q(.008)-F(3,N)>Q(.00791))
check((Q(.079)**2/2+Q(.079)/(2*N)+F(1,N*N))/(1-2/(Q(.00791)*N))<Q(.00315))
check(Q(.00315)/Q(.00791)<Q(.399))
check((Q(.921)-Q(.079)-Q(.399))**2>Q(.00315))
check(3*Q(.399)+Q(5.5)*Q(.079)<Q(1.64))
check(4*Q(.399)+7*Q(.079)<Q(2.15))
check((1-Q(.69))*T/2>3)
check((1-Q(.69))*T>6)
check((Q(.0033)*N*T-2)**2>8*N*T)
check(Q(.69)+F(2,3)*Q(.69)**2>1+F(3,2)*Q(.0033)+1/(N*T))

# Projected ambient constants.
check(Q(187.08)**2<N)
check(Q(4.79)**2>Q(22.93))
check(Q(4.79)*Q(187.08)*(1-S)>Q(22.93))
check(1+T*(1+1/(Q(4.79)*Q(187.08)-1))<Q(22.93))
check(F(7,6)*T+F(7,2)==H)
check(Q(5.39)**2>H and Q(5.39)+1/Q(187.08)<C)
check(C/Q(187.08)<Q(.02887))
check(S-(H-S)/399>Q(.9039))
check(S-(H-S)/64>Q(.5356))
check(33*Q(.9039)-F(528,N)>H)
check(55*Q(.5356)-F(1485,N)>H)
check(F(1431,N)<Q(.041))
check(H/(S-Q(.94))<847)
check(H/(S-Q(.90))<400)
check(H/(S-Q(.80))<167)
check(H/(S-Q(.50))<62)
check(H/(S-Q(.40))<51)
check(H/(S-Q(.30))<44)

def jensen(b,h,s,p=4):
    x=s-(p-1)*h/(b*N)
    assert x>0
    return x**p*N/h**(p-1)

def full(b,medium,extra):
    return 1+sl/(b*N)+(H+Q(.041))*medium**4/(b**4*N**3)+extra

check(jensen(Q(.94),H,S)>full(Q(.94),400,4*C**4/(Q(.94)**3*N)))
check(jensen(Q(.90),H,S)>full(Q(.90),400,6*847**4/(Q(.90)**3*N**3)))
check(jensen(Q(.80),H,S)>full(Q(.80),400,0))
check(jensen(Q(.50),H,S)>full(Q(.50),167,0))
check(jensen(Q(.40),H,S)>1+59*58/(Q(.40)*N))
check(jensen(Q(.30),H,S)>1+48*47/(Q(.30)*N))

# Residual quartics after removing the giant-line stars.
for B,loss,start in [(Q(.94),Q(.02887),5),(Q(.90),Q(.0242),7)]:
    for q in range(start,33):
        b0=B-q*loss
        h=H-Q(.9039)*q+F(q*(q-1),2*N)
        s=S-F(q,N)
        upper=1+sl/(b0**2*N)+(h+Q(.041))*400**4/(b0**4*N**3)
        check(b0>0 and h>0 and jensen(b0,h,s)>upper,1)

# Final low block and ambient exclusions.
check(F(13,12)*T+F(13,2)*Q(.30)<Q(25.68))
check(jensen(Q(.04),Q(25.68),S,3)>42)
check(F(38,37)*T+19*Q(.04)<Q(23.26))
check(2*S*N>261**2 and 261*S/Q(23.26)>Q(10.9))
check(S**3*(S-Q(.04))*N*(1-1/Q(10.9))*(1-2/Q(10.9))>Q(23.26)**3)
check(Q(4.79)/Q(187.08)<Q(.02607))
check(1-Q(.02607)/(Q(.113)-Q(.02607))>Q(.70))
print(f'{counters[0]} exact range-independent inequalities and {counters[1]} residual-star ranges passed')
