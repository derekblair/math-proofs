"""Exact rational height-six projected-block audit, n >= 24,000."""
from fractions import Fraction as Q
from math import comb

N=24000
def verify(t,k):
    B=1-k
    T=k*N
    F=1+t*(1+1/(T-1))
    S=1-F/T
    assert k*k*N>F and S>B
    H=lambda x: min(j*t/(j-1)+j*x/2 for j in range(2,20))
    H0=H(B)
    assert H0<28
    # Strictly impossible counts for >=300 and >=40 point lines.
    qh=next(q for q in range(2,40) if q*(S-(H0-S)/299)-Q(comb(q,2),N)>H0)
    ql=next(q for q in range(2,240) if q*(S-(H0-S)/39)-Q(comb(q,2),N)>H0)
    long_delta=Q(comb(ql-1,2),N)
    checks=skips=covers=0; mmin=None
    for i in range(120,(1000*B).__ceil__()):
        l=Q(i,1000); u=min(B,Q(i+1,1000)); h=H(u); gap=S-u
        cap=(h-l)//gap
        J=1
        while J*gap+Q((J-1)**2,N)<h-l:J+=1
        for q in range(qh if cap>=300 else 1):
            y=l-Q(q*J,N)
            hp=h-q*(S-(h-S)/299)+Q(comb(q,2),N)
            if y<=0:
                # No uncovered point can survive; a cover makes every removed
                # line individually long enough to violate Bonferroni.
                assert q>0 and hp<S-Q(q,N)
                length=max(Q(300),l*N-(q-1)*J)
                assert q*(S-(h-S)/(length-1))-Q(comb(q,2),N)>h
                covers+=1;continue
            if hp<S-Q(q,N):
                skips+=1;continue
            z=S-Q(q,N)-3*hp/(y*N)
            assert z>0,(i,q,'residual Jensen')
            a=min(39,cap)
            small=Q(max(0,a-2)*max(0,a-3))*u/(y*y*N)
            long=0 if cap<40 else (hp+long_delta)*min(cap,299)**4/(y**4*N**3)
            m=N*z**4/hp**3 - 1 - small - long
            assert m>0,(i,q,float(m))
            mmin=m if mmin is None else min(m,mmin)
            checks+=1
    for i in range(20,120):
        l,u=Q(i,1000),Q(i+1,1000)
        h=19*t/18+19*u/2
        cap=(h-l)//(S-u)
        z=S-2*h/(l*N)
        assert z>0 and N*z**3/h**2>max(1,cap-1),(i,float(N*z**3/h**2),cap)
    assert 2*S*N>215**2
    h=47*t/46+Q(47,100)
    v=215*S/h
    assert v>2
    assert h**3<N*S**3*(S-Q(1,50))*(1-1/v)*(1-2/v)
    print(t,k,'forbidden heavy/long counts',qh,ql,'long cap correction',long_delta,
          'quartic comparisons',checks,'impossible cases',skips,'cover cases',covers,'min margin',float(mmin),'cubic checks 101')

if __name__=='__main__':
    verify(Q(12),Q(2607,100000))
    verify(Q(159,10),Q(2925,100000))
    verify(Q(79,4),Q(2946,100000))
