from math import comb

def K(n,j,w):
    def C(a,b):
        return comb(a,b) if 0<=b<=a else 0
    return sum((-1)**i*C(w,i)*C(n-w,j-i) for i in range(j+1))

n=23
types=[]
for a in range(256):
    for b in range(256-a):
        c=255-a-b
        if 49*a+9*b+c != 256*n-n*n:
            continue
        types.append((a,b,c))
assert types==[(a,638-6*a,5*a-383) for a in range(77,107)]
survive=[]
for counts in types:
    def numerator(j):
        return K(n,j,0)+K(n,j,n)+2*sum(a*K(n,j,w) for a,w in zip(counts,(8,10,11)))
    if numerator(4)%512==0:
        survive.append((counts[0],numerator(20)))
assert survive==[(81,-8192),(97,-1536)]
print("All 30 five-flip binary enumerators fail exact dual moments.")
