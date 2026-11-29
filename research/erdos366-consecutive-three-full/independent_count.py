"""Independent arithmetic count of unique values; does not compare gaps."""
from math import gcd, isqrt
import sys
from check import iroot

X=int(sys.argv[1]) if len(sys.argv)>1 else 10**26
bmax=iroot(X,4)
good=bytearray(b'\1')*(bmax+1)
for q in range(2,isqrt(bmax)+1):
    sq=q*q
    good[sq::sq]=b'\0'*(bmax//sq)
amount=0
streams=0
for c in range(1,iroot(X,5)+1):
    if not good[c]: continue
    Xc=X//c**5
    for b in range(1,iroot(Xc,4)+1):
        if good[b] and gcd(b,c)==1:
            streams+=1
            amount+=iroot(Xc//b**4,3)
print(streams,amount)
