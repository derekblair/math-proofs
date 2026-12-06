from math import comb
checked=0
for r in range(3,25):
    for s in range(r,r+30):
        D=s+(r+1)//2+2
        n=s+r+3
        N=2*D+r-1
        assert N==2*n-(3 if r%2==0 else 2)
        assert N-2>=2*r+4
        for m in range(3,N-r):
            h=N-m
            a=h*m-m*(D-1)+comb(m,2)
            assert 2*a==m*(h+r)
            assert a-h>r*(m-1)
            checked+=1
        for k in range(1,r+1):
            for b in range(s if k==r else k,s-r+k+1):
                upper=k*(b-1)+comb(k,2)+k*(r-k)+3*k
                lower=k*D-1
                assert 2*(lower-upper)>=k*(r+1-k)-2>=r-2>0
                checked+=1
print(f'{checked} bounded degree/Hall arithmetic controls')
