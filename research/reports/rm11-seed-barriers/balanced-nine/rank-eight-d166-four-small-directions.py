from itertools import combinations_with_replacement
from math import comb

def C(a,b):
    return comb(a,b) if 0<=b<=a else 0

def K(r,w):
    return sum((-1)**i*C(w,i)*C(23-w,r-i) for i in range(r+1))

M=[[K(r,0)+K(r,23),*[2*K(r,j) for j in range(1,12)]] for r in range(0,24,2)]
for k in range(5):
    m=255-k
    n=survivors=0
    for X in combinations_with_replacement(range(1,9),k):
        R=256*23-23**2-sum((23-2*j)**2 for j in X)-m
        if R<0 or R%8:
            continue
        for a in range(min(m,R//24)+1):
            b=R//8-3*a
            c=m-a-b
            if b<0 or c<0:
                continue
            n+=1
            if not all((v:=K0+sum(q[j-1] for j in X)+q[8]*a+q[9]*b+q[10]*c)>=0 and v%512==0 for K0,*q in M):
                continue
            survivors+=1
            print("surviving",X,(a,b,c))
    assert n==[21,203,1061,4025,12390][k] and survivors==0
    print(k,n,survivors)
