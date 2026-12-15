"""Recompute each spectrum representative and literal global minima of the replayed class."""
from pathlib import Path
from sys import argv

def ix(v,w):
    return min(v,w),max(v,w)

def path(p):
    return {ix(v,w) for v,w in zip(p,p[1:])}

def paths(n,E,first,finish):
    ad=[[] for _ in range(n)]
    for v,w in E:
        ad[v].append(w);ad[w].append(v)
    p=[first]
    def go(u,left):
        if not left:
            yield path(p)
            return
        for v in ad[u]:
            if v not in left or (v==finish and len(left)!=1):continue
            p.append(v)
            yield from go(v,left-{v})
            p.pop()
    yield from go(first,set(range(n))-{first})

def reach(n,E):
    S={0}
    while True:
        Z=S|{v for u,v in E if u in S}|{u for u,v in E if v in S}
        if Z==S:return len(S)==n
        S=Z

def shade(n,b):
    r=path(list(range(n))); blue=path(b); E=r|blue
    assert not r&blue
    p=[0,n-1,b[0],b[-1]]
    return p,tuple(sum(reach(n,E-U) for U in paths(n,E,p[0],p[k]))
                   if p[0]!=p[k] and len({p[j] for j in range(1,4) if j!=k})==2 else 0
                   for k in range(1,4))

def cycles(n,E):
    for v,w in E:
        if v!=0:continue
        for P in paths(n,E-{(v,w)},0,w):
            other=next(b for a,b in P if a==0)
            if other<w:yield P|{(v,w)}

def glue(a,b):
    n,j,x,bp=a
    m,k,y,cp=b
    A=path(list(range(n)))|path(bp)
    B=path(list(range(m)))|path(cp)
    el=[0,n-1,bp[0],bp[-1]]
    er=[0,m-1,cp[0],cp[-1]]
    E=A|{(u+n,v+n) for u,v in B}|{(u,v+n) for u,v in zip(el,er)}
    assert len(E)==2*(n+m)
    return sum(reach(n+m,E-H) for H in cycles(n+m,E))//2

def run(file):
    report=[]
    for line in Path(file).read_text().splitlines():
        if line.startswith('order '):continue
        n,j,c0,c1,c2,*b=map(int,line.split())
        pp,c=shade(n,b)
        assert c==(c0,c1,c2)
        assert j==sum(1<<(4*i+k) for i in range(4) for k in range(i+1,4) if pp[i]==pp[k])
        report.append((n,j,c,b))
    assert len(report)==685
    print('all',len(report),'profile representatives checked with literal paths')
    best={}
    for a in report:
        for b in report:
            if a[1]&b[1]:continue
            n=a[0]+b[0]
            d=sum(x*y for x,y in zip(a[2],b[2]))
            if n not in best or d<best[n][0]:best[n]=(d,a,b)
    for n in sorted(best):
        d,a,b=best[n]
        assert glue(a,b)==d
        assert n<15 or d==16
        print(n,'minimum over cut joins',d,'witness shore sizes',a[0],b[0])

if __name__=='__main__':
    run(argv[1])
