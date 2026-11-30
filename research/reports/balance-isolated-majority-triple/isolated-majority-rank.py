"""Second exact replay: fixed component ranks, merged by independent order statistics."""
from fractions import Fraction
from math import comb, factorial
from itertools import accumulate
from sys import argv

def merge_poly(xs, ys):
    """Integer convolution with base 256**stride, chosen so no carry between slots."""
    stride = (max(xs).bit_length()+max(ys).bit_length()+min(len(xs),len(ys)).bit_length()+7)//8
    x = int.from_bytes(b''.join(v.to_bytes(stride, 'little') for v in xs),'little')
    y = int.from_bytes(b''.join(v.to_bytes(stride, 'little') for v in ys),'little')
    count = len(xs)+len(ys)-1
    raw = (x*y).to_bytes(stride*count, 'little')
    return [int.from_bytes(raw[k:k+stride],'little') for k in range(0,len(raw),stride)]

def between(weight_a, weight_b):
    """Exact P(a<b). The k-th entry is the integer weight of rank k+1."""
    na,nb = len(weight_a),len(weight_b)
    prefix = [0,*accumulate(weight_a)]
    f = [comb(na,j)*w for j,w in enumerate(prefix)]
    g = [comb(nb-1,j)*w for j,w in enumerate(weight_b)]
    fg = merge_poly(f,g)
    d=na+nb-1
    value=0
    scale=factorial(d)
    for k,w in enumerate(fg):
        value+=w*scale
        if k<d: scale=(scale*(k+1))//(d-k)
    return Fraction(nb*value,factorial(d+1)*sum(weight_a)*sum(weight_b))

def example(n=1464, r=7, a=605, m=1400):
    wx=[comb(n-k-1,r-1) if a<k and n-k>=r else 0 for k in range(1,n)]
    wz=[int(k==m) for k in range(1,2*m)]
    wy=wx[::-1]
    assert sum(wx)==comb(n-a-1,r)
    p,q=between(wx,wz),between(wx,wy)
    assert p>Fraction(2,3) and Fraction(1,2)<q<Fraction(2,3)
    print('n,r,a,m',n,r,a,m, 'size',2*n+2*m-3)
    print('short',float(p),'outer',float(q))
    if len(argv)>1:
        with open(argv[1]) as f:
            f.readline(); t,u,v=(int(f.readline()) for _ in range(3))
        assert p==Fraction(u,t) and q==Fraction(v,t)
        print('both exact reduced fractions agree with GMP recurrence')
    return p,q

if __name__=='__main__': example()
