# Exact-rational branch-and-bound certificate for
#  Phi(t,d,E)=t(1-t)+E-(t/d)E^2/(t^2+E) <= beta
# on 0<t<1, 0<d<=min(t,1-t), 0<=E<=U(t,d),
# U=min(beta s^2, d(s-d)+beta d^2 (s-d)^2/(d^2+beta (s-d)^2)), s=1-t.
import sys, math
from fractions import Fraction as Fr
beta=Fr(sys.argv[1]) if len(sys.argv)>1 else Fr(3,10)
def Tbar(t0,t1):
    if t0<=Fr(1,2)<=t1: return Fr(1,4)
    return max(t0*(1-t0),t1*(1-t1))
def Ubar(t0,t1,d0,d1):
    s1=1-t0; a=beta*s1*s1
    if s1-d0<=0: return a
    X1=beta*(s1-d0)**2
    b=d1*(s1-d0)+d1*d1*X1/(d1*d1+X1)
    return min(a,b)
def psibound(k,c,Ub):
    # max over E in [0,Ub] of psi(E)=E-kE^2/(c+E), psi concave
    psi=lambda E: E-k*E*E/(c+E)
    dpsi=lambda E: 1-k*(E*E+2*c*E)/((c+E)**2)
    if k>1:
        Es=float(c)*(math.sqrt(float(k)/float(k-1))-1)
        E0=min(Fr(Es).limit_denominator(10**9),Ub)
    else:
        E0=Ub
    if E0<0: E0=Fr(0)
    g=dpsi(E0)
    return psi(E0)+max(g*(0-E0),g*(Ub-E0))
stats={'boxes':0,'maxdepth':0,'worst':Fr(-1)}
def check(t0,t1,d0,d1,depth):
    stats['boxes']+=1; stats['maxdepth']=max(stats['maxdepth'],depth)
    if d0>t1 or d0>=1-t0: return True  # empty: domain is d<=t, d<1-t
    d1e=min(d1,t1,1-t0)
    k=max(Fr(1),t0/d1e)
    c=t1*t1
    Ub=Ubar(t0,t1,d0,d1e)
    bound=Tbar(t0,t1)+psibound(k,c,Ub)
    if bound<=beta:
        if bound>stats['worst']: stats['worst']=bound
        return True
    if depth>40: 
        print('FAIL',float(t0),float(t1),float(d0),float(d1),float(bound)); return False
    if (t1-t0)>=(d1-d0):
        m=(t0+t1)/2; return check(t0,m,d0,d1,depth+1) and check(m,t1,d0,d1,depth+1)
    else:
        m=(d0+d1)/2; return check(t0,t1,d0,m,depth+1) and check(t0,t1,m,d1,depth+1)
sys.setrecursionlimit(10000)
ok=check(Fr(0),Fr(1),Fr(0),Fr(1,2),0)
print('beta',beta,'OK' if ok else 'NOT CERTIFIED',stats['boxes'],'boxes depth',stats['maxdepth'],'max leaf bound',float(stats['worst']))
