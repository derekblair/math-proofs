from collections import Counter
from itertools import combinations_with_replacement

# x000 eliminated by structural argument, exactly one contact required for
# each surviving 001; guards 012 and 022 have capacity two per point.
WORS = tuple(''.join(map(str,w)) for w in combinations_with_replacement(range(3),3) if any(w))
slots = [tuple(w.count(str(i)) for i in range(3)) for w in WORS]
def profiles(i,n,rem,stock=()):
    if i==len(WORS):
        if n==0 and not any(rem):
            w=dict(zip(WORS,stock))
            if w['001']<=2*(w['012']+w['022']):
                yield {k:v for k,v in w.items() if v}
        return
    for m in range(n+1):
        r=tuple(x-m*y for x,y in zip(rem,slots[i]))
        if min(r)<0:break
        yield from profiles(i+1,n-m,r,(*stock,m))
def c2(n): return n*(n-1)//2
def classic_bounds(p,w):
    base=[[] for i in range(3)]
    for key,count in w.items():
        t=list(map(int,key));d=sum(t)
        for c in t:base[c].extend([8-d+c]*count)
    # Only type 1 and 2 can have deficient ports. Pair the remaining
    # deficient half-edges into mixed or equal types whenever possible.
    a,b=p[1],2*p[2]
    for mixed in range(min(a,b)+1):
        if (a-mixed)%2 or (b-mixed)%2:continue
        X=[q[:] for q in base]
        X[1]+=[4]*(a-mixed)+[3]*mixed;X[2]+=[4]*mixed+[3]*(b-mixed)
        min_paths=0;caps=[]
        for n,Q in zip(p,X):
            assert len(Q)==3*n
            if n==0:continue
            Q.sort(reverse=True);caps+=Q[:n]
            k,r=divmod(sum(Q),n)
            lo=(n-r)*k*k+r*(k+1)**2-sum(x*x for x in Q)
            assert lo%2==0
            min_paths+=lo//2
        upper=sum(m*i for i,m in enumerate(sorted(caps)))
        yield (min_paths-upper,mixed,min_paths,upper)

seen=[]
for p2 in range(3):
    p1=24-2*p2
    p0=31-p2-p1
    p=(p0,p1,p2)
    for w in profiles(0,23,(3*p0,2*p1,p2)):
        rows=list(classic_bounds(p,w));assert rows
        old=min(rows)
        if w.get('001'):
            assert w.get('012') in (1,2) and '022' not in w
            assert '002' not in w
            reason="guard geometry"; bound=None
        elif w.get('002'):
            assert w=={'002':1,'011':22}
            reason="single type-two savings 32";bound=old[0]+32
        else:
            assert w=={'011':21,'111':2}
            reason="mixed 011/111 savings 27";bound=old[0]+27
        if bound is not None:assert bound>0
        seen.append((p,w,old[0],bound))
        print(p,w,rows,'--> ',reason,bound)
assert len(seen)==5
assert sorted(t[2] for t in seen)==[-121,-79,-42,-31,-24]
