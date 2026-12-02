# own re-derivation of ladder numbers
from math import comb
U2={n:comb(n,2) for n in range(1,7)}; U2[7]=17
for n in range(8,15):
    best=0; arg=None
    # disconnected: split a+b=n, a,b>=1
    cands=[]
    for a in range(1,n):
        cands.append((U2[a]+U2[n-a],('disc',a,n-a)))
    # cut vertex: sides a,b>=2, a+b=n+1
    for a in range(2,n):
        b=n+1-a
        if b>=2 and a<n and b<n: cands.append((U2[a]+U2[b],('cut',a,b)))
    # delete vertex of degree<=3
    cands.append((U2[n-1]+3,('del',)))
    best=max(cands)
    U2[n]=best[0]
    print(n,best,[c for c in cands if c[0]==best[0]])
print('U2',[U2[n] for n in range(8,15)])
# LADDER3: min-degree deletion: e - floor(2e/n) <= U(n-1)
def nxt(prev,n):
    e=0
    while True:
        e+=1
        if e-(2*e//n)>prev: return e-1
U={n:U2[n] for n in range(8,14)}
U[14]=nxt(U[13],14); U[15]=nxt(U[14],15)
print('U(14),U(15) from U2(13)=36:',U[14],U[15])
# with CH up to 12 only: U(13)
print('U(13) from U2(12)=%d: %d'%(U2[12],nxt(U2[12],13)))
# (2,5) uniqueness: which splits reach 30 at n=11
n=11
print([ (a,n+1-a,U2[a]+U2[n+1-a]) for a in range(2,n)])
print('del',U2[10]+3)
