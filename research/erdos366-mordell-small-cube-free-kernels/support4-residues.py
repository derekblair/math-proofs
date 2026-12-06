from functools import lru_cache

PRIMES=(2,3,5,7)
MODULI=(7,9,13,19,27,31,37,43,61,67,73,109,127,139,151,157,163,181,193,199,343,729,49,169)

@lru_cache(None)
def residues(C,m):
    return {C*x**3%m for x in range(m)}

rows=[(1,1,1,1)]
for p in PRIMES:
    rows=[new for q,r,a,b in rows for new in (
        (q,r,a,b),(p*q,r,p*a,b),(p*p*q,r,p*a,b),
        (q,p*r,a,p*b),(q,p*p*r,a,p*b))]
assert len(rows)==625
outside=[(q,r,a,b) for q,r,a,b in rows if q<=r and q*r>(6324 if q*r%2==0 else 790)]
assert len(outside)==58
survive=[]
for q,r,a,b in outside:
    C,D=q*a**3,r*b**3
    if all(any((x-1)%m in residues(D,m) or (x+1)%m in residues(D,m) for x in residues(C,m)) for m in MODULI):
        survive.append((q,r))
assert len(survive)==13 and sum(q==1 for q,r in survive)==10
rest=sorted((q,r) for q,r in survive if q!=1)
assert rest==[(6,1225),(36,1225),(98,225)]
print(len(outside),len(survive),rest)

fixed = []
for q,r,a,b in outside:
    C,D=q*a**3,r*b**3
    signs=[s for s in (-1,1) if all(any((x+s)%m in residues(D,m) for x in residues(C,m)) for m in MODULI)]
    if signs: fixed.append((q,r,signs))
assert sorted((q,r) for q,r,s in fixed if q!=1)==rest
print('fixed signs:', sorted((q,r,s) for q,r,s in fixed if q!=1))
