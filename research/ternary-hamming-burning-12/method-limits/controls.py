from math import comb, floor, sqrt, log

def cap_reference(n):
    a = n - (2*n//3) - 1
    z = 0
    for x in range(max(0, n-(a+1)-(a+2)), a+1):
        for y in range(max(0, n-x-(a+2)), min(a+1,n-x)+1):
            z += comb(n,x)*comb(n-x,y)
    return z

def tail(n,d):
    r = 2*n//3-d
    c = 1
    v = 0
    for i in range(r+1):
        v += (r+1-i)*c*(1<<i)
        c = c*(n-i)//(i+1)
    return v

for n in (192,384,768,1536,3072,6144,12288):
    z = cap_reference(n)
    for c in (0.65,0.95):
        d = floor(c*sqrt(n*log(n)))
        t = tail(n,d)
        order = 'above' if t > z else 'at or below'
        print(f'n={n:5} coefficient={c:.2f} d={d:3} tail/reference={t/z:.6g} ({order})')
