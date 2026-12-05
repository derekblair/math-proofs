from math import exp, expm1, log, log1p
from random import Random

def acceptance_values(a,b):
    r=(b-a)/a
    log_c=-log1p(r)/(b-a)
    left=r/(1+r) if r>=1 else 1/(1+r)
    right=exp(a*log_c)/-expm1(b*log_c)
    return left,right,log_c

def test():
    rng=Random(246801)
    worst=[1.,1.]
    count=0
    for _ in range(2500):
        b=10**(-12*rng.random())
        gap=10**(-13*rng.random())
        a=b*(1-gap)
        if a<=0.0 or a==b:continue
        x,y,l=acceptance_values(a,b)
        worst[0]=min(worst[0],x)
        worst[1]=min(worst[1],y)
        assert min(x,y)>=.5-1e-12 and max(x,y)<=1.0+1e-12
        d=b-a
        L=-l
        v=L*rng.random()
        right=-expm1(-d*v)/-expm1(-d*L)
        assert v/L-1e-12<=right<=1+1e-12
        count+=1
    for a,b in [(1/2,1),(1/20,1),(.25,.250000000005),(1e-8,1.00000001e-8)]:
        ml,mr,l=acceptance_values(a,b)
        r=(b-a)/a
        L=-l
        d=b-a
        z=b*L
        sums=[0.,0.]
        N=12000
        for _ in range(N):
            u1=rng.random()
            u=u1 if r>=1 else u1*rng.random()
            s=-r*log(u)
            al=-expm1(-s) if r>=1 else -expm1(-s)/s
            v=log1p(rng.random()*expm1(z))/b if z<700 else L+log(rng.random())/b
            av=-expm1(-d*v)/-expm1(-d*L)
            sums[0]+=al
            sums[1]+=av
        assert abs(sums[0]/N-ml)<.018 and abs(sums[1]/N-mr)<.018
    print(f'{count} acceptance enclosure fixtures including close rates; minimum observed means {worst}')
    print('96000 sampled proposal-probability evaluations agree with the analytical means.')

if __name__=='__main__':test()
