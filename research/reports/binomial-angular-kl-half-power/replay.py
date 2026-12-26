"""Numerical spot checks; they are not a proof of the analytic bounds."""
from math import lgamma,log,log1p,exp,sqrt,pi

def moments(n,p,x):
    lower=upper=total=0.0
    for k in range(n+1):
        q=k/n
        v=(k*log(q/p) if k else 0) + ((n-k)*(log1p(-q)-log1p(-p)) if n>k else 0)
        l=lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)+k*log(p)+(n-k)*log1p(-p)
        tilt=exp(l+x*v)
        total+=tilt
        if k>n*p:upper+=tilt
        else:lower+=exp(l)
    return lower+upper,total

if __name__=='__main__':
    count=0
    for n in [*range(1,121),161,263,512,1010,1997]:
        for p in [1e-5,.001,.004,.013,.071,.24,.49,.5,.51,.77,.93,.989,.998,.99999]:
            for x in [.0,.31,.82,.95,80/81,168/169,.997,.9999]:
                a=1-x
                one,two=moments(n,p,x)
                assert one<=2+sqrt(pi)+1/sqrt(2*a)+1e-8
                assert two<=2+sqrt(pi)+sqrt(2/a)+1e-8
                if x>=168/169:assert one<=1/sqrt(a)+1e-8
                if x>=80/81:assert two<=2/sqrt(a)-1+1e-8
                count+=1
    print(count,'numerical finite (n,p,x) checks')
