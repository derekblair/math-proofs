#!/usr/bin/env python3
from math import comb
from fractions import Fraction
a,d,k=89,13,9
L=a+d+1;N=2*L-1
u,z,v=L-d,L,L+d
m=2*d-1
T=P=Q=0
for i in range(k+1):
    for j in range(k+1):
        w=comb(a+i,i)*comb(a+k-j,k-j)
        t=comb(m+j,j)*comb(m+j+k-i,k-i)
        T+=w*t
        P+=w*(t-comb(d-1+j,j)*comb(m+j+k-i,k-i))
        Q+=w*(t-comb(m+j+k-i,m))
# Independent exact recurrence over ordinary interleaving words.
def dp(which):
    old=None
    for i in range(N+1):
        S=[[0]*(k+1) for _ in range(k+1)]
        for x in range(k+1):
            for y in range(k+1):
                if not (i or x or y):S[x][y]=1
                if i and (i!=v or y==k) and (which!=1 or i!=z or x):
                    S[x][y]+=old[x][y]
                if x and i>=u:S[x][y]+=S[x-1][y]
                if y and i<v and (which!=2 or y!=k or x):S[x][y]+=S[x][y-1]
        old=S
    return old[k][k]
assert (T,P,Q)==tuple(map(dp,range(3)))
assert 2*T<3*P and T<2*Q and 3*Q<2*T
print("N,L,d,k",N,L,d,k,"vertex order",N+2*k)
print("T,P,Q",T,P,Q)
print("short",Fraction(P,T),"long",Fraction(Q,T))
print("exact signed margins",3*P-2*T,2*T-3*Q,2*Q-T)
