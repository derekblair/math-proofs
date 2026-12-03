# LADDER3 (native, Neon review pending): how far up the chord lemma CH must go. For n <= n0 use LADDER2 (D2C(n));
# for n > n0 use: splits, or delete a min-degree vertex (deg <= floor(2e/n)), or e > n^2/4 => circumference <= 7 => EG.
import sys
def lad(n0,N=16):
    U={n:(min(n*(n-1)//2,17 if n==7 else 10**9)) for n in range(0,8)}
    for n in range(8,N):
        sp=max([U[a]+U[n-a] for a in range(1,n)]+[U[a]+U[n+1-a] for a in range(2,n) if 2<=n+1-a<n])
        if n<=n0: U[n]=max(sp,U[n-1]+3); continue
        best=sp
        for e in range(sp+1,n*(n-1)//2+1):
            if e>n*n//4 and e>7*(n-1)//2: continue   # pancyclic + EG
            if e-(2*e)//n<=U[n-1]: best=e       # deletion possible
        U[n]=best
    return U
for n0 in (10,11,12,13,14):
    U=lad(n0)
    print('CH up to',n0,{n:U[n] for n in range(8,16)},
          '(1,6)13v>=40:', 'closed' if U[13]<40 else 'OPEN', '(0,7)14v>=50:', 'closed' if U[14]<50 else 'OPEN',
          '15v>=50:', 'closed' if U[15]<50 else 'OPEN', '(2,5)11v=30 only K6.K6:', U[11]==30 and U[10]+3<30)
