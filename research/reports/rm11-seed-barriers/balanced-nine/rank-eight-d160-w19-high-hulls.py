from collections import Counter
from pathlib import Path

d=Path(__file__).with_name('rank-eight-d160-high-flips-small-shapes.py').read_text()
exec(d.split('for w,smax in')[0])
def dp(k,opts):
    if any(not x for x in opts):return False
    target=32*k;off=64*k
    reach={0:1<<off}
    for a in opts:
        new={}
        for e,b in reach.items():
            for t,s in a:
                if e+t>target:continue
                new[e+t]=new.get(e+t,0)| (b<<s if s>=0 else b>>-s)
        if not new:return False
        reach=new
    b=reach.get(target,0)
    return any((b>>(off+8*c))&1 for c in range(k+1))

def constxor(k,A,flag):
    J=list(range(2,k+1,4))
    data=[]
    for i,a in enumerate(A):
        z=(1 if flag[i] else -1)
        opts=set()
        for j in J:
            d=(-1 if j%8==2 else 1)*j
            if abs(a) in {abs(3*d-z*p) for p in PAL}:
                opts.add(((j*j)//4, -z*d//2))
        data.append(tuple(sorted(opts)))
    return tuple(sorted(data))

def halfxor(k,A):
    dat=[]
    for i,a in enumerate(A):
        opts=set()
        if i<64:
            for t in range(-k,k+1,2):
                if t%4:continue
                v=a-3*t
                if v in PAL:opts.add((t*t//4,t//2))
                if -v in PAL:opts.add((t*t//4,-t//2))
        else:opts={(1,-1),(9,3)}
        dat.append(tuple(sorted(opts)))
    return tuple(sorted(dat))

for k in (12,14,16,18):
    seen=set();hits=set()
    for r,s,w,A in shape_bank(7):
        if r<=4 and hist_feasible(k,A,4):hits.add((r,s,w,'ref'))
    for r in (5,6):
        for size in range(r+1,8):
            if r==5 and size==7:
                extras=[(j,t) for j in range(2,r+1) for t in (-1,1)]
            else:extras=[(0,1)]
            for e,t in extras:
                v=[0]*(1<<r);v[0]=1
                for j in range(r):v[1<<j]=1
                if e:v[(1<<e)-1]=t
                a=[(((-1)**r*u+1)%3)-1 for u in H(v)]
                w=(128>>r)*sum(u!=0 for u in a)
                A=[(128>>r)*u for u in H(a)]+[0]*(128-(1<<r))
                if r==6:
                    q=halfxor(k,A)
                    key=('half',r,size,w,q)
                    if key not in seen and dp(k,q):hits.add((r,size,w,'half'))
                    seen.add(key)
                    fl=[(u,b) for u in range(7) for b in (0,1)]
                else:fl=[(0,0),(0,1)]
                for u,b in fl:
                    mask=(1<<u)-1
                    F=[int(i<(1<<r))*(b^((i&mask).bit_count()&1)) for i in range(128)]
                    q=constxor(k,A,F);key=('zero',r,size,w,q)
                    if key not in seen and dp(k,q):hits.add((r,size,w,'ref' if u==0 and b==0 else 'changed'))
                    seen.add(key)
    print(k,sorted(hits),flush=True)
