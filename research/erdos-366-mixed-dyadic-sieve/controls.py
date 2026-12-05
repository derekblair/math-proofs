from math import isqrt
from subprocess import run
from re import search
MAX=2_000_000
spf=list(range(MAX+1))
for p in range(2,isqrt(MAX)+1):
    if spf[p]==p:
        for n in range(p*p,MAX+1,p):
            if spf[n]==n:
                spf[n]=p
def full(n,k):
    while n>1:
        p=spf[n]
        t=0
        while n%p==0:
            n//=p
            t+=1
        if t<k:
            return False
    return True
S=[i for i in range(1,MAX+1)if full(i,3)]
for X in (11,128,1000,10000,12167,12168,71543,250000,MAX):
    W=[]
    for u in S:
        if u>X:break
        if u>1 and full(u-1,2):W.append((u-1,u,0))
        if u<X and full(u+1,2):W.append((u,u+1,1))
    p=run(['./mixed',str(X)],text=True,capture_output=True,check=True)
    lines=p.stdout.splitlines()
    assert sorted(W)==[tuple(map(int,s.split())) for s in lines[:-1]],(X,W,lines)
    assert int(search(r'endpoints (\d+)',lines[-1])[1])==sum(1 for u in S if u<=X)
    print(X,len(W),lines[-1])
