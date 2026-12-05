def parts(n, lo=5):
    if n==0:
        yield ()
    for p in range(lo, n+1):
        for tail in parts(n-p,p):
            yield (p,*tail)
P=list(parts(24))
print('cycle-length partitions',len(P))

for k in range(6):
    for b in range(8):
        for c in range(8):
            assert not (b+2*c<=k-3 and k<=2*b+3*c)
for F in (3,4):
    for w012 in range(4):
        if 5*w012+4*(3-w012)<=17-F:
            assert 3-w012>=F-2

tested=guarded=0
for p2 in range(13):
    for p3 in range(9):
        if 2*p2+3*p3>24: continue
        for R in range(p2+1):
            for T in range((p2-R)//2+1):
                for n000 in range((2*(R+T))//3+1):
                    for n001 in range(2*(R+T)-3*n000+1):
                        tested+=1
                        if 48-n001-2*n000+R+2*T<=48-2*p2-6*p3:
                            assert p2==p3==n000==n001==R==T==0
                            guarded+=1
print('conservative integer profiles',tested,'guarded survivors',guarded)
