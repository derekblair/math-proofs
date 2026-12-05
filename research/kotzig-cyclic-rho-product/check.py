"""Exact tests of the modular product lift. Hall (1952) provides existence."""
from itertools import combinations_with_replacement
from collections import Counter


def path(n):
    # Walecki graceful labels on the n-edge path.
    return [(i,i+1) for i in range(n)], [i//2 if i%2==0 else n-i//2 for i in range(n+1)]


def star(n):
    return [(0,i) for i in range(1,n+1)],list(range(n+1))


def rho(E,F):
    m=2*len(E)+1
    assert len(set(F.values()))==len(F) and all(0<=x<m for x in F.values())
    signed=Counter((F[y]-F[x])%m for e in E for x,y in (e,e[::-1]))
    assert signed==Counter(range(1,m)), signed


def hall_candidate(rs,q):
    assert len(rs)==q and sum(rs)%q==0
    p=[0]*q
    def run(i,unused,shifted):
        if i==q:
            return True
        if i==0:
            nums=(0,)
        else:
            nums=range(q)
        for x in nums:
            fx=1<<x; fy=1<<((x-rs[i])%q)
            if unused&fx and shifted&fy:
                p[i]=x
                if run(i+1,unused^fx,shifted^fy):
                    return True
        return False
    assert run(0,(1<<q)-1,(1<<q)-1)
    return p


def expand(S,g,T,f,root,attachment):
    n=len(T); k=len(S); m=2*n+1; q=2*k+1
    assert len(attachment)==q
    f=[(x-f[root])%m for x in f]
    rho(T,dict(enumerate(f))); rho(S,dict(enumerate(g)))
    F={(-1,v):m*g[v] for v in range(k+1)}
    E=[((-1,a),(-1,b)) for a,b in S]
    depth={root:0}
    Q=[root]
    for x in Q:
        for a,b in T:
            y=b if x==a else a if x==b else None
            if y is not None and y not in depth:
                depth[y]=depth[x]+1
                Q.append(y)
    assert len(depth)==len(f)==n+1
    p=hall_candidate([g[s] for s in attachment],q)
    for i,s in enumerate(attachment):
        def point(v): return (-1,s) if v==root else (i,v)
        for v in depth:
            if v!=root:
                F[point(v)]=f[v]+m*(((-1)**(depth[v]-1)*p[i])%q)
        E.extend((point(a),point(b)) for a,b in T)
    assert len(E)==q*n+k and len(F)==len(E)+1
    rho(E,F)
    return E,F


def cyclic_control(E,F):
    m=2*len(E)+1
    covered=Counter(tuple(sorted(((F[a]+j)%m,(F[b]+j)%m)))
                    for a,b in E for j in range(m))
    assert covered==Counter(combinations_with_replacement(range(m),2))-Counter((j,j) for j in range(m))


if __name__=='__main__':
    # A noncaterpillar: a 3-star with all three spokes subdivided.
    H=[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6)]
    h=[0,1,2,4,6,8,7]
    rho(H,dict(enumerate(h)))
    count=distributed=0
    for k in range(1,5):
        q=2*k+1
        for S,g in (path(k),star(k)):
            for s in combinations_with_replacement(range(k+1),q):
                if sum(g[v] for v in s)%q:
                    continue
                for T,f,rt in [(*path(3),0),(*star(3),1),(H,h,0),(H,h,4)]:
                    E,F=expand(S,g,T,f,rt,s)
                    count+=1
                    distributed+=len(set(s))>1
    E,F=expand(*path(2),H,h,0,[0,0,1,1,2])
    cyclic_control(E,F)
    print(count, 'exact lifted rho-labelings,',distributed,'distributed, literal cyclic decomposition passed')
