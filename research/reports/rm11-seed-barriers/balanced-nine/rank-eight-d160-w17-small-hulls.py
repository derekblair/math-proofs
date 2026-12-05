from pathlib import Path
from collections import defaultdict
src=Path(__file__).with_name('rank-eight-d160-w19-high-hulls.py').read_text()
exec(src.split('for k in (12,14,16,18):')[0])

def canon(E,S,r):
    if len(E)==2:
        a,b=E;u,v=S
        return min((a.bit_count(),b.bit_count(),(a&b).bit_count(),u,v),(b.bit_count(),a.bit_count(),(a&b).bit_count(),v,u))
    return E,S

shapes=[]
for r in (5,6):
 for s in range(r+1,9):
    D={}
    L=1<<r
    for E in combinations([i for i in range(L) if i.bit_count()>=2],s-r-1):
     for S in product((-1,1),repeat=len(E)):
        D.setdefault(canon(E,S,r),(E,S))
    for E,S in D.values():
        v=[0]*L;v[0]=1
        for i in range(r):v[1<<i]=1
        for x,sg in zip(E,S):v[x]=sg
        a=[(((-1)**r*u+1)%3)-1 for u in H(v)]
        w=(128//L)*sum(t!=0 for t in a)
        A=[(128//L)*u for u in H(a)]+[0]*(128-L)
        flags=[]
        if r==5:
            flags=[(0,0),(0,1)]
        elif len(E)==1:
            x=E[0];seen=set()
            for u in range(L):
                t=((x&u).bit_count(),(u&~x).bit_count())
                if t in seen:continue
                seen.add(t)
                for b in (0,1):flags.append((u,b))
        else:
            for h in range(r+1):
                for b in (0,1):flags.append(((1<<h)-1,b))
        shapes.append((r,s,w,A,flags))

for k in range(6,17,2):
    hits=set();seen={}
    for r,s,w,A,flags in shapes:
        if s<=7 and k<=10:continue
        if r==6:
            a=halfxor(k,A)
            if a not in seen:seen[a]=dp(k,a)
            if seen[a]:hits.add((r,s,w,'half'))
        for u,b in flags:
            F=[int(i<(1<<r))*(b^((i&u).bit_count()&1)) for i in range(128)]
            a=constxor(k,A,F)
            if a not in seen:seen[a]=dp(k,a)
            if seen[a]:hits.add((r,s,w,'ref' if not(u or b) else 'changed'))
    if k>=14:
        for r,s,w,A in shape_bank(8):
            if 6<=s<=8 and r<=4 and hist_feasible(k,A,4):hits.add((r,s,w,'ref'))
    print(k,sorted(hits),flush=True)
