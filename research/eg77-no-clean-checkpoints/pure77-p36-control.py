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

# Independently enumerate the digit profiles for at most one unguarded 001.
from itertools import combinations_with_replacement
words=[''.join(map(str,w)) for w in combinations_with_replacement(range(3),3)]
digit={w:tuple(w.count(str(i)) for i in range(3)) for w in words}
def profiles(W,n,slots,head=()):
    if not W:
        if n==0 and slots==(0,0,0):yield dict(head)
        return
    w=W[0]
    for c in range(n+1):
        r=tuple(x-c*y for x,y in zip(slots,digit[w]))
        if min(r)<0:break
        yield from profiles(W[1:],n-c,r,head+((w,c),) if c else head)
found={0:[],1:[]}
for b in range(2):
    for p2 in range(2):
        p1=24-2*p2;p0=32-p1-p2
        for x in profiles([w for w in words if w!='000'],24,(3*p0,2*p1,p2)):
            G=x.get('001',0)-b
            if not 0<=G<=2*(x.get('012',0)+x.get('022',0)):continue
            found[b].append(x)
assert found=={0:[{'011':24}],1:[{'001':1,'011':22,'111':1},{'001':3,'011':20,'012':1}]},found
print('roster if at most one unguarded 001',found)
