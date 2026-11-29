from itertools import product
from math import gcd, lcm

def partitions(n,lower=1):
    if n==0:
        yield ()
        return
    for k in range(lower,n+1):
        for part in partitions(n-k,k):
            yield (k,)+part
def groups(n):
    factors=[]
    for p in range(2,n+1):
        a=0
        while n%p==0:
            n//=p
            a+=1
        if a:
            factors.append([tuple(p**j for j in s) for s in partitions(a)])
    for tup in product(*factors):
        yield tuple(t for block in tup for t in block)
def orders(m, rs):
    V=list(product(*(range(a) for a in m)))
    idx={v:i for i,v in enumerate(V)}
    options=[[v for v in V if all(a*b%c==0 for b,c in zip(v,m))] for a in m]
    results=set(); bounds=set();count=0
    for images in product(*options):
        f=[]
        for x in V:
            f.append(idx[tuple(sum(i*v[j] for i,v in zip(x,images))%r for j,r in enumerate(m))])
        if len(set(f))!=len(V):
            continue
        count+=1
        seen=set();order=1
        for i in range(len(V)):
            if i in seen:
                continue
            j=i;n=0
            while j not in seen:
                seen.add(j);n+=1;j=f[j]
            assert j==i
            order=lcm(order,n)
        results.add(order)
        for r in rs:
            q=order//gcd(order,r)
            exp_image=1
            for axis in range(len(m)):
                t=idx[tuple(int(j==axis) for j in range(len(m)))]
                sums=[0]*len(m)
                for _ in range(q):
                    for j,x in enumerate(V[t]):
                        sums[j]+=x
                    for z in range(r):
                        t=f[t]
                exp_image=lcm(exp_image,*(a//gcd(a,b) for a,b in zip(m,sums)))
            bounds.add((r,q,exp_image,order))
    assert count>0
    return count,sorted(results),sorted(bounds)
def maximal(ds):
    return [d for d in sorted(ds) if not any(e!=d and e%d==0 for e in ds)]
# For s<=12 it is harmless to allow any choice of the minimum image.
# At s>12 the failed union bound also gives a finite upper limit on a_1.
choices={s:{1,2,3} for s in range(1,13)}
for s in range(13,29):
    choices[s]=set()
    for a in range(s,(16*s)//(s-12)+1):
        div=[d for d in range(s,a+1) if a%d==0]
        for b,c in product(div,repeat=2):
            if min(a,b,c)!=s or (b*c)%a:
                continue
            if 16*b*c+8*a*c+4*a*b < a*b*c:
                continue
            choices[s].add((a,b,c).index(s)+1)

assert [max(s for s in choices if r in choices[s]) for r in (1,2,3)]==[28,20,16]
periods=range(1,9)
quasi=set(range(1,6))
groups_seen=0
types_seen=0
counts={}
rows=set()
def popkind(r,K,q,m,order):
    d=r*q*m
    if any(k%d==0 for k in periods):return "known period"
    if r*q in quasi:return "known square-zero power"
    if (r==2 and K==(9,) and q==3) or (r==1 and K==(3,9) and order==6 and m==3):
        return "odd cubic power two"
    if r==3 and order==2 and (K,q,m) in (((3,3),2,3),((3,5),2,3),((3,5),2,5)):
        return "negative moving field"
    if len(K)==1:
        p=K[0]
        if order in {11:{5,10}, 13:{4,12}, 17:{16}, 19:{9,18}, 23:{11,22}}.get(p,()):
            assert r%order!=0
            return "prime moving field"
        if r==1 and p==25 and order in (10,20):return "cyclic 25 lift"
        if r==1 and p==27 and order in (9,18):return "cyclic 27 lift"
    if r==1 and K==(5,5) and order in (10,20):return "Jordan lift in 25"
    if r==1 and K==(5,5) and order in (12,24):return "moving field 25"
    if r==1 and K==(3,3,3) and order in (13,26):return "moving field 27"
    if r==1 and K==(3,3,3) and order==8 and m==3:return "field 9 plus fixed line"
    if r==3 and K==(3,3) and order in (4,8):return "moving field 9"
    if r==3 and K==(5,) and order==4:return "moving field 5"
    if r==3 and K==(3,5) and order==4 and m in (1,3):return "mixed field 5 and 3"
    raise RuntimeError((r,K,q,m,order))
for n in range(1,29,2):
    for K in groups(n):
        groups_seen+=1
        _,_,bounds=orders(K,choices[n])
        for r,q,m,order in bounds:
            label=popkind(r,K,q,m,order)
            counts[label]=counts.get(label,0)+1
            types_seen+=1
            if label not in ("known period","known square-zero power"):
                rows.add((r,K,q,m,order,label))
for row in sorted(rows):print(*row)
print("group types",groups_seen,"action parameter tuples",types_seen)
for k in sorted(counts): print(k,counts[k])
