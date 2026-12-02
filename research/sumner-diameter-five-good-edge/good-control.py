from fractions import Fraction as F
for m in range(4,500):
    P=3*m+1;T=12*m;R=T-2*P;s=2*m-1;k=3;w=m
    assert F(T*k+1,2*(k-1))+w+1<=2*R
    K=(k-1)*((R+w)//(w+1))+1
    assert K<=2*s
print('exact illustrative m-family checks 4..499')
n=0
for m in range(4,300):
    for L in range(1,151):
        P=(L+1)*m+L-1
        T=4*m*(L+1)
        R=T-2*P
        s=L*(m-1)+1
        k=4 if L<=2 else 9
        w=R//2-1
        assert R%2==0 and w>=0
        slack=2*R-(F(T*k+1,2*(k-1))+w+1)
        formula=F(m*(L+1),3)-3*L+F(17,6) if L<=2 else F(3*m*(L+1),4)-3*L+F(47,16)
        assert slack == formula and slack>0
        assert (k-1)*((R+w)//(w+1))+1<=2*s
        n+=1
print('exact uniform-size criterion controls:',n)
