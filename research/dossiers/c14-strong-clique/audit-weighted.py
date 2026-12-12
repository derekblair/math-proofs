"""Independent C14 catalogue, using tuple matrices and exact isomorphisms."""
from collections import defaultdict
from itertools import combinations
from functools import lru_cache
def extend(a,mask):
    n=len(a)
    row=tuple(1+((mask>>i)&1) for i in range(n))
    return tuple((*a[i],row[i]) for i in range(n))+(row+(0,),)
def iso(a,b,pa,pb):
    n=len(a)
    opts=[[j for j in range(n) if pa[i]==pb[j]] for i in range(n)]
    order=sorted(range(n),key=lambda i:len(opts[i]))
    p={}
    def f(i,free):
        if i==n:return True
        j=order[i]
        for z in opts[j]:
            if z in free and all(a[j][k]==b[z][y] for k,y in p.items()):
                p[j]=z
                if f(i+1,free-{z}):return True
                del p[j]
        return False
    return f(0,set(range(n)))
def sig(a):
    deg=[sum(x) for x in a]
    profiles=tuple((deg[i],sorted(deg[j] for j,v in enumerate(a[i]) if v==2)) for i in range(len(a)))
    profiles=tuple((d,tuple(x)) for d,x in profiles)
    return tuple(sorted(profiles)),profiles
def closes(a):
    n=len(a); last=n-1
    if n<7:return False
    # Keep a fixed mask while iterating the next choices.
    @lru_cache(None)
    def search(u,free,total):
        if total+a[u][last]==14 and free.bit_count()<=n-3:return True
        if total>=13:return False
        choices=free
        while choices:
            bit=choices&-choices;choices^=bit;v=bit.bit_length()-1
            if search(v,free^bit,total+a[u][v]):return True
        return False
    full=(1<<last)-1
    answer=any(search(i,full^(1<<i),a[last][i]) for i in range(last))
    search.cache_clear()
    return answer
bank=[()]
counts=[]
for n in range(14):
    counts.append(len(bank))
    if n==13:break
    out=defaultdict(list); seen=set()
    for old in bank:
        for label in range(1<<n):
            a=extend(old,label)
            if a in seen:continue
            seen.add(a)
            if closes(a):continue
            key,profiles=sig(a)
            if not any(iso(a,b,profiles,p) for b,p in out[key]):
                out[key].append((a,profiles))
    bank=[a for cell in out.values() for a,_ in cell]
assert counts==[1,1,2,4,11,34,156,661,521,187,37,13,2,1],counts
assert all(a==1 for i,row in enumerate(bank[0]) for j,a in enumerate(row) if i!=j)
print(counts)
