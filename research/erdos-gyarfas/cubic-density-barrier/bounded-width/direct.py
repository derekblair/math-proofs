# Independent count: preserve entire graph; expand trees only to target
# depth; validate newly formed cycles directly from the new vertex.
from itertools import combinations

def partition(n,minval=1):
    if n==0:
        return [[]]
    return [[i]+x for i in range(minval,n+1)
            for x in partition(n-i,i)]

def count(w, target, forbid):
    census=[0]*(target+1)
    for start in partition(w):
        g=[[] for _ in start]
        a=list(start)
        def run(depth):
            census[depth]+=1
            if depth==target: return
            for x,y in combinations(tuple(i for i,z in enumerate(a) if z),2):
                r=len(g)
                g.append([x,y]); g[x].append(r); g[y].append(r)
                def simple_cycle(v,used,ell):
                    if ell>=max(forbid): return False
                    for z in g[v]:
                        if z==r and ell+1 in forbid: return True
                        if not ((used>>z)&1) and simple_cycle(z,used|1<<z,ell+1):
                            return True
                    return False
                if not simple_cycle(r,1<<r,0):
                    a[x]-=1;a[y]-=1;a.append(2)
                    run(depth+1)
                    a[x]+=1;a[y]+=1;a.pop()
                g.pop();g[x].pop();g[y].pop()
        run(0)
    assert census[-1]==0 and census[-2]>0
    return census
for w,l in enumerate((0,1,3,5,8),1):
    print(w,count(w,l+1,{4,8} if w==5 else {4}))
