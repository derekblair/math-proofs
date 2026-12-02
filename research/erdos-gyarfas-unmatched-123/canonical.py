from itertools import permutations, product
from functools import cache

def canonical(adj):
    n=len(adj)
    degrees=[x.bit_count() for x in adj]
    order={d:i for i,d in enumerate(sorted(set(degrees)))}
    c=tuple(order[d] for d in degrees)
    while True:
        sig=[(c[i], tuple(sorted(c[j] for j in range(n) if adj[i]>>j&1))) for i in range(n)]
        order={x:i for i,x in enumerate(sorted(set(sig)))}
        nxt=tuple(order[x] for x in sig)
        if nxt==c: break
        c=nxt
    cells=[[i for i in range(n) if c[i]==v] for v in range(len(order))]
    best=None
    def reps(cell):
        groups=[]
        for u in cell:
            for C in groups:
                v=C[0]; eligible=~((1<<u)|(1<<v))
                if adj[u]&eligible==adj[v]&eligible:C.append(u);break
            else:groups.append([u])
        def go(used):
            if sum(used)==len(cell):yield ();return
            for r,C in enumerate(groups):
                k=used[r]
                if k==len(C):continue
                used[r]+=1
                for end in go(used):yield (C[k],)+end
                used[r]-=1
        return go([0]*len(groups))
    for choices in product(*[tuple(reps(x)) for x in cells]):
        p=tuple(x for cell in choices for x in cell)
        test=tuple(sum(1<<j for j in range(n) if adj[u]>>p[j]&1) for u in p)
        if best is None or test<best:best=test
    return best

@cache
def unlabelled(n):
    if n<=1:return ((0,)*n,)
    seen=set()
    for prev in unlabelled(n-1):
        for mask in range(1<<(n-1)):
            next=tuple(old|(((mask>>i)&1)<<(n-1)) for i,old in enumerate(prev))+(mask,)
            seen.add(canonical(next))
    exp=[1,1,2,4,11,34,156,1044,12346]
    if n<len(exp): assert len(seen)==exp[n],(n,len(seen))
    print("isomorphism classes",n,len(seen),flush=True)
    return tuple(sorted(seen))
