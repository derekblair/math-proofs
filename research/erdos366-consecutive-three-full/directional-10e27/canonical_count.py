"""Independent exact count of canonical 3-full values (no adjacency tests)."""
from math import gcd, isqrt
import sys

def iroot(n,e):
    if n < 2: return n
    x=1<<((n.bit_length()+e-1)//e)
    while True:
        y=((e-1)*x+n//x**(e-1))//e
        if y>=x: return x
        x=y

X=int(sys.argv[1])
lim=iroot(X,4)
squarefree=bytearray(b'\1')*(lim+1)
for q in range(2,isqrt(lim)+1):
    q2=q*q
    squarefree[q2::q2]=b'\0'*(lim//q2)
count=canonical=0
for c in range(1,iroot(X,5)+1):
    if not squarefree[c]: continue
    rem=X//(c**5)
    for b in range(1,iroot(rem,4)+1):
        if not squarefree[b] or gcd(b,c)!=1: continue
        canonical+=1
        count+=iroot(rem//(b**4),3)
print(f"bound={X} canonical={canonical} count={count}")
