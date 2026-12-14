"""Exact rational projected-block boundaries for two transfer regimes."""
from fractions import Fraction as Q
from math import comb

N=26000


def verify(t,S,B,k):
    T=k*N
    factor=1+t*(1+1/(T-1))
    assert k*k*N>factor and 1-factor/T > S > B
    assert 7*t/6+7*B/2<28
    # q=31 heavy stars or q=117 long stars cannot all lie in h members.
    H=7*t/6+7*B/2
    gamma=S-(H-S)/399
    beta=S-(H-S)/39
    assert 31*gamma-Q(comb(31,2),N)>H
    assert 117*beta-Q(comb(117,2),N)>H
    assert Q(comb(116,2),N)<Q(257,1000)
    tall=skip=0; minmargin=None
    for i in range(120,(1000*B).__ceil__()):
        l=Q(i,1000);u=min(B,Q(i+1,1000))
        h=7*t/6+7*u/2
        gap=S-u
        assert gap>0
        absL=(h-l)//gap
        L=1
        while L*gap+Q((L-1)**2,N)<h-l:L+=1
        gamma=S-(h-S)/399
        for q in range(31 if absL>=400 else 1):
            b0=l-Q(q*L,N)
            assert b0>0,(i,q,h,absL,L,'cannot certify any residual points')
            hp=h-q*gamma+Q(comb(q,2),N)
            if hp < S-Q(q,N):
                skip+=1;continue
            z=S-Q(q,N)-3*hp/(b0*N)
            assert z>0,(i,q,z)
            a=min(39,absL)
            short=max(0,a-2)*max(0,a-3)
            mid=0 if absL<40 else (hp+Q(257,1000))*min(absL,399)**4/(b0**4*N**3)
            upper=1+short*u/(b0*b0*N)+mid
            lower=N*z**4/hp**3
            m=lower-upper
            if minmargin is None or m<minmargin[0]:minmargin=(m,i,q,lower,upper,L,absL)
            assert m>0,(i,q,float(lower),float(upper))
            tall+=1

    # Cubic by generic line comparison for an intermediate small block count.
    # q=19 is allowed since b≥sqrt(2s), and improves h in this range.
    for j in range(20,120):
        l,u=Q(j,1000),Q(j+1,1000)
        h=19*t/18+19*u/2
        a=(h-l)//(S-u)
        z=S-2*h/(l*N)
        assert z>0 and N*z**3/h**2>max(1,a-1),(j,float(N*z**3/h**2),a)

    # Exact end cubic: b² ≥ 2s, so b > 224 at all n≥26k; q=47 valid.
    h=47*t/46+47*Q(1,100)/1
    v=224*S/h
    assert v>2
    assert h**3 < N*S**3*(S-Q(1,50))*(1-1/v)*(1-2/v)

    print(t,S,B,k,'quartic tested',tall,'impossible residuals',skip,
          'min',float(minmargin[0]),'cell',minmargin[1:3],'cubic 101 exact comparisons')


if __name__=='__main__':
    verify(Q(41,2),Q(97189,100000),Q(97054,100000),Q(2946,100000))
    verify(Q(159,10),Q(975,1000),Q(97393,100000),Q(2607,100000))
