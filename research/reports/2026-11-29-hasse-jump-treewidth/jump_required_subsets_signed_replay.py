from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product, permutations

@cache
def weak_orders(n):
    orders=[]
    for g in range(1,n+1):
        orders.extend(w for w in product(range(g),repeat=n) if len(set(w))==g)
    return tuple(orders) if n else ((),)

def cover_reduction(n,E):
    R=set(E)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if (i,k) in R and (k,j) in R:
                    R.add((i,j))
    return tuple(sorted((i,j) for i,j in R
                        if not any((i,h) in R and (h,j) in R for h in range(n))))

def direct(n,E):
    # Use actual linear orders for independence from the quotient criterion.
    counted=set()
    E=set(E)
    for p in permutations(range(n)):
        index={x:i for i,x in enumerate(p)}
        if any(index[i]>index[j] for i,j in E):
            continue
        bumps=tuple(x for x in zip(p,p[1:]) if x in E)
        for k in range(len(bumps)+1):
            counted.update(tuple(sorted(c)) for c in combinations(bumps,k))
    return Counter(map(len,counted))

def rank_choices(n,E):
    for r in weak_orders(n):
        ins=[0]*n
        outs=[0]*n
        z=0
        fail=False
        for i,j in E:
            if r[i]>r[j]:
                fail=True; break
            if r[i]==r[j]:
                ins[j]+=1; outs[i]+=1; z+=1
                if ins[j]>1 or outs[i]>1:
                    fail=True; break
        if not fail:
            yield r,ins,outs,z

def one_bag(n,E):
    result=Counter()
    for r,_,_,z in rank_choices(n,E):
        result[z]+=(-1)**(n+z+len(set(r)))
    return +result

def child(n,E,B):
    result=Counter()
    for r,I,O,z in rank_choices(n,E):
        pin=sorted({r[b] for b in B})
        canon=[pin.index(r[b]) for b in B]
        boundary=tuple(canon),tuple(I[b] for b in B),tuple(O[b] for b in B),z
        result[boundary]+=(-1)**(z+len(set(r))-len(pin))
    return result

def join(n,n1,E1,n2,E2,B):
    a=child(n1,E1,B)
    b=child(n2,E2,B)
    c=Counter()
    for (r,I,O,z),a0 in a.items():
        for (r2,I2,O2,z2),b0 in b.items():
            if r!=r2: continue
            if any(x+y>1 for x,y in zip(I,I2)) or any(x+y>1 for x,y in zip(O,O2)):
                continue
            c[z+z2]+=a0*b0*(-1)**(n+len(set(r)))
    return +c

if __name__=='__main__':
    cases=0
    for n in range(6):
        opts=tuple(combinations(range(n),2))
        unique=set()
        for m in range(1<<len(opts)):
            unique.add(cover_reduction(n,[e for j,e in enumerate(opts) if (m>>j)&1]))
        for E in unique:
            a=direct(n,E); b=one_bag(n,E)
            assert a==b,(n,E,a,b)
        cases+=len(unique)
    print(cases,'naturally-labeled Hasse graphs through order 5 passed signed ranks vs direct linear orders')
    covers=[(0,2),(2,1),(0,3),(3,1)]
    path=[(0,2),(2,1)]
    z=join(4,3,path,3,path,(0,1))
    assert z==direct(4,covers)
    print('genuine two-child join with two hidden vertices passed:',dict(sorted(z.items())))
