"""Exact capability-set arithmetic only, no cryptosystem or production code."""
from itertools import product

def prefix(r,c,m,mode,orders=None):
    u=v=0; ans=[]
    if mode=='major':
        k=m.bit_length()-1
        return f'{r:0{k}b}'+f'{c:0{k}b}'
    for l in range(m.bit_length()-2,-1,-1):
        x,y=(r>>l)&1,(c>>l)&1
        axis=orders[(l,u,v)] if orders is not None else (u+v)%2
        ans.extend((y,x) if axis else (x,y))
        u,v=2*u+x,2*v+y
    return tuple(ans)

def tree_covers(labels,punctured):
    candidates=set(labels)-set(punctured)
    live_nodes=set(candidates)
    cut=[]
    while live_nodes:
        p=max(live_nodes,key=len); live_nodes.remove(p)
        if not p:
            cut.append(p); continue
        other=p[:-1]+(1-p[-1],) if isinstance(p,tuple) else p[:-1]+str(1-int(p[-1]))
        if other in live_nodes:
            live_nodes.remove(other); live_nodes.add(p[:-1])
        else:
            cut.append(p)
    def covered(p,leaf): return leaf[:len(p)]==p
    assert all(sum(covered(p,leaf) for p in cut)==(leaf in candidates) for leaf in labels)
    return len(cut)

def strips(m,mode,orders=None):
    pts=list(product(range(m),repeat=2))
    labels={pt:prefix(*pt,m,mode,orders) for pt in pts}
    assert len(set(labels.values()))==m*m
    return [[tree_covers(labels.values(),[labels[pt] for pt in pts if pt[axis]==i])
             for i in range(m)] for axis in (0,1)]

for k in range(1,6):
    m=1<<k
    assert strips(m,'major')==[[k]*m,[m*k]*m]
    assert strips(m,'check')==[[3*m//2-2]*m,[3*m//2-1]*m]
print("all rows/columns checked through 32x32 for both layouts")
m=4
sq=[(1,0,0)]+[(0,u,v) for u,v in product(range(2),repeat=2)]
scores=[max(sum(strips(m,'check',dict(zip(sq,b))),[])) for b in product(range(2),repeat=len(sq))]
assert min(scores)==5 and len(scores)==32
print("all 32 interleaving layouts checked at 4x4; optimum 5")
assert 1535*32==49120 and 10240*32==327680
print("1024x1024: exact storage arithmetic")
