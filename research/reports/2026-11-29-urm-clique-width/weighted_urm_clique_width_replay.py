from itertools import product, combinations
from collections import Counter

def model(sizes, fallback=False):
    k=len(sizes)
    types=[('S',i,i) for i in range(k)]+[('P',i,j) for i,j in combinations(range(k),2)]
    T=len(types)
    ix={a:b for b,a in enumerate(types)}
    unequal=[]
    complete={(2*t,2*t+1) for t in range(T)}
    for i,j in combinations(range(k),2):
        p=ix['P',i,j]
        complete.update({(2*i,2*p+1),(2*p,2*j+1)})
        unequal.extend([(2*p,2*i+1),(2*j,2*p+1)])
    slots=sum(([i,j] for _,i,j in types),[])
    verts=[(s,v) for s,c in enumerate(slots) for v in range(sizes[c])]
    E={(u,v) for u in verts for v in verts
       if (u[0],v[0]) in complete or ((u[0],v[0]) in unequal and u[1]!=v[1])}
    Eextra=set()
    Mfallback=tuple(((2*T,a),(2*T+1,a)) for a in range(T))
    if fallback:
        Eextra.update(Mfallback)
        Eextra.update((a,v) for a,_ in Mfallback for v in verts if v[0]%2)
        Eextra.update((v,b) for _,b in Mfallback for v in verts if not v[0]%2)
    return T,types,ix,complete,unequal,slots,verts,E,Eextra,Mfallback

def eval_linear(sizes,fallback=False):
    T,types,ix,c,u,slots,V,E,F,B=model(sizes,fallback)
    labels={}
    edges=set()
    def add(a,x): labels[x]=a
    def eta(a,b):
        edges.update((v,w) for v,x in labels.items() for w,y in labels.items() if x==a and y==b)
    def rename(a,b):
        for v in labels:
            if labels[v]==a: labels[v]=b
    for i in range(max([0]+sizes)):
        for s,co in enumerate(slots):
            if i<sizes[co]: add(2*T+s,(s,i))
        for a,b in u:
            eta(2*T+a,b); eta(a,2*T+b)
        for s in range(2*T): rename(2*T+s,s)
    for a,b in c: eta(a,b)
    if fallback:
        for s in range(2,2*T): rename(s,s%2)
        for a,b in B:
            add(4,a); add(5,b); eta(4,5); rename(4,2); rename(5,3)
        eta(0,3); eta(2,1)
    assert edges==E|F

def restricted(M,E):
    left=[x for x,y in M]; right=[y for x,y in M]
    assert len(set(left))==len(left) and len(set(right))==len(right)
    row=[{j for j,y in enumerate(right) if i!=j and (x,y) in E}
         for i,x in enumerate(left)]
    alive=set(range(len(M)))
    while alive:
        ending={i for i in alive if row[i].isdisjoint(alive)}
        if not ending: return False
        alive-=ending
    return True

def choices(sizes,H):
    k=len(sizes)
    T,types,idx,_,_,_,vertices,E,EF,F=model(sizes,True)
    Mopts=[]
    for t,(kind,i,j) in enumerate(types):
        if kind=='S':
            Mopts.append(tuple(((2*t,a),(2*t+1,a)) for a in range(sizes[i])))
        else:
            Mopts.append(tuple(((2*t,a),(2*t+1,b)) for a in range(sizes[i]) for b in range(sizes[j])
                               if (i,a,j,b) in H))
    Z=EF|E
    if not restricted(F,Z): raise AssertionError('fallback invalid')
    fv={v for e in F for v in e}
    for e in Z:
        if fv.isdisjoint(e) and restricted(F+(e,),Z):
            raise AssertionError('fallback extension')
    weight_T_good=0
    for M in product(*Mopts):
        if not restricted(M,E): continue
        weight_T_good+=1
        used={v for e in M for v in e}
        for e in Z:
            if used.isdisjoint(e) and restricted(M+(e,),Z):
                raise AssertionError('original extension')
    true=sum(all((i,c[i],j,c[j]) in H for i,j in combinations(range(k),2))
             for c in product(*(range(a) for a in sizes)))
    assert weight_T_good==true
    return true

if __name__=='__main__':
    for sizes in [[1],[3],[0,1],[1,3,2],[2,2,2],[3,2,1,4]]:
        for fallback in [False,True]: eval_linear(sizes,fallback)
    sizes=[2,2,2]
    candidates=[(i,a,j,b) for i,j in combinations(range(3),2) for a,b in product(range(2),repeat=2)]
    hist=Counter()
    for mask in range(1<<len(candidates)):
        H={e for i,e in enumerate(candidates) if (mask>>i)&1}
        hist[choices(sizes,H)]+=1
    print('4096 source supports with own and fallback zero-extension checks:',dict(sorted(hist.items())))
