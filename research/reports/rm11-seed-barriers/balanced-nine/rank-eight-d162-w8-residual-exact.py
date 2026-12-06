from math import comb
from pathlib import Path

def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,j,a):return sum((-1)**x*C(a,x)*C(n-a,j-x) for x in range(j+1))
def res(n,lo):
    J=list(range(lo,n//2+1))
    u=(n%2)**2
    s=[(n-2*h)**2-u for h in J]
    mat=[[K(n,j,0)+K(n,j,n),*[2*K(n,j,a) for a in J]] for j in range(0,n+1,2)]
    def dfs(i,l,v,rem):
        if rem<0:return
        if i==len(J)-2:
            x,d=divmod(rem,s[i])
            if d or x>l:return
            row=(*v,x,l-x)
            if all((z:=a+sum(b*c for b,c in zip(m,row)))>=0 and z%256==0 for a,*m in mat):
                yield row
            return
        for a in range(1+min(l,rem//s[i])):
            yield from dfs(i+1,l-a,[*v,a],rem-a*s[i])
    return J,list(dfs(0,127,[],128*n-n*n-127*u))

def dot(x,y):return sum(a*b for a,b in zip(x,y))
if __name__=='__main__':
    # Reuse the exact projective affine Walsh/MacWilliams enumerator.
    from runpy import run_path
    solve=run_path(str(Path(__file__).with_name('rank-eight-d162-few-flips-unpaired-moments.py')))['solve']
    t=11
    J,R=res(29-t,9-t//2)
    a=(2,2,-1,2,-1,2)
    b=(-1,2,2,-1,-1,2)
    for i,q in enumerate(J):
        for j in range(t+1):
            x,y=sorted(min(w,29-w) for w in (q+j,q+t-j))
            if x>=9:assert a[i]+b[x-9]+b[y-9]>=0
    assert len(R)==982
    L=max(dot(a,v) for v in R)
    print('max residual score',L,flush=True)
    for cap in (28,):
        V=solve(29,9,cap,11)
        survive=[v for v in V if not v[2] or L+dot(b,v)-b[2]>=0]
        print('cap',cap,'before',len(V),'after',len(survive),
            'minimum of nine-or-ten',min(v[0]+v[1] for v in survive),
            'eleven present',sum(v[2]>0 for v in survive),flush=True)
        if cap==28:
            assert len(V)==75 and len(survive)==18 and all(v[2]==0 for v in survive)
