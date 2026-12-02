"""The marked 6-cut pairing on parity spectra factors through a symplectic space."""
from itertools import permutations,combinations
from pathlib import Path
from collections import Counter

pair=list(combinations(range(6),2))
states=[]
for p in pair:
    a,b,c,d=sorted(set(range(6))-set(p))
    for q in ((a,b,c,d),(a,c,b,d),(a,d,b,c)):
        states.append((p,tuple(sorted(tuple(sorted(t)) for t in (q[:2],q[2:])))))
I={q:i for i,q in enumerate(states)}

def project(rows):
    z=0
    for i in range(15):
        a,b,c=[v%2 for v in rows[3*i:3*i+3]]
        z|=(a^c)<<(2*i)
        z|=(b^c)<<(2*i+1)
    return z

def move(x,p):
    Y=[0]*45
    for j,(e,q) in enumerate(states):
        if j%3==2:continue
        if not x>>(2*(j//3)+(j%3))&1:continue
        P=tuple(sorted(p[v] for v in e))
        Q=tuple(sorted(tuple(sorted(p[v] for v in t)) for t in q))
        Y[I[P,Q]]=1
    return project(Y)

def insert(D,x):
    for j in sorted(D,reverse=True):
        if x>>j&1:x^=D[j]
    if x:D[x.bit_length()-1]=x

def acc(folder):
    R={}
    for n in range(6,10):
        prof=0
        for row in Path(folder,f'profiles-{n}.txt').read_text().splitlines():
            a=list(map(int,row.split()));s=a[1];P=a[3:3+n]
            port=[0,n-1,P[0],P[s-1],P[s],P[-1]]
            if len(set(port))<6:continue
            prof+=1
            x=project(a[3+n:])
            insert(R,x)
        print('order',n,'distinct-port profiles',prof,'accumulated parity rank',len(R))
    D={}
    for p in permutations(range(6)):
        for x in R.values():
            insert(D,move(x,p))
    E=0x15555555
    def sw(x):
        return ((x&E)<<1)|((x>>1)&E)
    assert all((x&sw(y)).bit_count()%2==0 for x in D.values() for y in D.values())
    print('port-permutation closed parity rank',len(D),'symplectic ambient 30')
    return D
if __name__=='__main__':
    import sys
    acc(sys.argv[1])

def ms(vertices):
    if not vertices: yield ();return
    a,*tail=vertices
    for b in tail:
        for x in ms([i for i in tail if i!=b]):
            yield ((a,b),*x)

M=list(ms(list(range(6))))
MI={m:i for i,m in enumerate(M)}
H=[sum(1<<i for i,x in enumerate(M) if not set(m)&set(x)) for m in M]
def constrain(s,p):
    f={}
    for i,(e,q) in enumerate(states):
        M0=tuple(sorted((e,*q)))
        i0=i//3
        a=sum(s[3*i0+j] for j in range(3) if j!=i%3)%2
        if M0 in f:assert f[M0]==a
        f[M0]=a
    z=sum(f[m]<<i for i,m in enumerate(M))
    forced={(a,b) for a,b in pair if p[a]==p[b]}
    D={}
    for i,m in enumerate(M):
        if forced<=set(m):insert(D,H[i])
    before=len(D);insert(D,z)
    assert len(D)==before
    return z,tuple(sorted(forced))

def all_check(folder, size):
    span={};graphs=0
    for n in range(6,size+1):
        for row in Path(folder,f'profiles-{n}.txt').read_text().splitlines():
            a=list(map(int,row.split()));s=a[1];P=a[3:3+n]
            port=[0,n-1,P[0],P[s-1],P[s],P[-1]]
            z,f=constrain(a[3+n:],port)
            b=span.setdefault(f,{})
            old=len(b);insert(b,z);graphs+=1
            if n==6 and not f and len(b)>old:
                print('independent order-six parity specimen',s,P,'closure vector',z)
    C={len(k):max(map(len,(v for f,v in span.items() if len(f)==len(k)))) for k in span}
    print('exact incidence parity compatibility',graphs,'spectra; maximal observed rank by alias count',C)

if __name__=='__main__':
    all_check(sys.argv[1],9)
