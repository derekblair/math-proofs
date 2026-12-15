"""Independent trial-valuation sieve at a small bound."""
N=10000000
seen2=bytearray(b'\1')*(N+2)
seen3=bytearray(b'\1')*(N+2)
isprime=bytearray(b'\1')*(N+2)
for p in range(2,int((N+1)**0.5)+1):
    if isprime[p]:
        isprime[p*p::p]=b'\0'*((N+1-p*p)//p+1)
for p in range(2,N+2):
    if not isprime[p]:
        continue
    for e, flag in ((2,seen2),(3,seen3)):
        pe=p**e
        for j in range(p,N+2,p):
            if j%pe:
                flag[j]=0

# At the end, the flags have the desired meaning.
a=[(m-1,m) for m in range(2,N+1) if seen3[m] and seen2[m-1]]
b=[(m,m+1) for m in range(1,N+1) if seen3[m] and seen2[m+1]]
print("directional",a,"reverse",b)
assert not a and b==[(8,9),(12167,12168)]
