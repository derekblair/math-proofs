from math import isqrt
from subprocess import run
from re import search

N=10**6
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for i in range(p*p,N+1,p):
            if spf[i]==i:
                spf[i]=p

def cube_full(n):
    assert n>=1
    while n>1:
        p=spf[n]
        e=0
        while n%p==0:
            e+=1
            n//=p
        if e<3:
            return False
    return True

S={i for i in range(1,N+1)if cube_full(i)}
small=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
for L,R in ((1,8),(1,10**4),(513,456789),(1,N),(832333,N)):
    C={n for n in S if L<=n<=R}
    E={n for n in C if n%2==0}
    keys=[m for n in C if n%2 for m in (n-1,n+1)
          if L<=m<=R and m%8==0]
    K={m for m in keys if all(m%p!=0 or m%p**3==0 for p in small)}
    expected=sorted(m for m in E if m in K)
    p=run(['./scan',str(L),str(R)],capture_output=True,text=True,check=True)
    a=search(r'odd (\d+) unique keys (\d+) even (\d+) matches (\d+)',p.stdout)
    assert a and list(map(int,a.groups()))==[len(keys),len(K),len(E),len(expected)]
    assert [int(q.split()[-1])for q in p.stdout.splitlines()if q.startswith('even endpoint')]==expected
    print(L,R,len(C),len(E),len(K),len(expected))
