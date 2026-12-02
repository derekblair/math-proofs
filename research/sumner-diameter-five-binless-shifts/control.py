#!/usr/bin/env python3
from functools import cache
from itertools import combinations
from math import comb
from random import Random
rng = Random(57408033)

def random_host(M):
    out = [0]*M
    for x,y in combinations(range(M),2):
        if rng.randrange(2):
            x,y=y,x
        out[x] |= 1<<y
    return out

def categories(out,x,y):
    if not (out[x]>>y)&1:
        x,y=y,x
    others=((1<<len(out))-1)^((1<<x)|(1<<y))
    e = others & ~out[x] & ~out[y]
    f = others & out[x] & out[y]
    u = others & out[x] & ~out[y]
    w = others & ~out[x] & out[y]
    return x,y,e,f,u,w

def star_queue(jobs):
    used=need=0
    for _,_,size in sorted(jobs,key=lambda t:-t[2]):
        need=max(need,used+2*size)
        used+=size+1
    return need

def fill_pivot(out,x,y,jobs,py,px):
    c,d,e,f,u,w=categories(out,x,y)
    p,r=max(0,py-e.bit_count()),max(0,px-f.bit_count())
    assert p+r<=min(u.bit_count(),w.bit_count())
    val=lambda z: bool(z)
    V=list(range(len(out)))
    incoming=[z for z in V if e>>z&1]
    outgoing=[z for z in V if f>>z&1]
    for m in u,w:
        ar=[z for z in V if m>>z&1]
        incoming += ar[:p]
        outgoing += ar[p:p+r]
    assert not set(incoming)&set(outgoing)
    used={c,d}
    arcs=[]
    for sign,pool in [(0,incoming),(1,outgoing)]:
        for _,center,size in sorted((j for j in jobs if j[0]==sign),key=lambda q:-q[2]):
            h=[c,d][center]
            eligible=[z for z in pool if z not in used and
                ((out[z]>>h&1) if sign==0 else (out[h]>>z&1))]
            assert len(eligible)>=2*size
            for root in eligible:
                leaf=[z for z in eligible if ((out[root]>>z&1) if sign==0 else (out[z]>>root&1))]
                if len(leaf)>=size:
                    break
            else:
                assert False
            used.add(root); used.update(leaf[:size])
            arcs += [(root,h) if sign==0 else (h,root)]
            arcs += [(root,z) if sign==0 else (z,root) for z in leaf[:size]]
    assert len(used)==2+sum(sz+1 for _,_,sz in jobs)
    assert all(val(out[z]>>q&1) for z,q in arcs)

pair_checks=pivots=five_tests=triple_tests=0
for _ in range(2500):
    a,b=rng.randrange(1,5),rng.randrange(1,5)
    jobs=[(sig,rng.randrange(2),rng.randrange(1,5)) for sig,num in [(0,a),(1,b)] for _ in range(num)]
    V=sum(t[2] for t in jobs)
    M=2*(V+a+b+1)
    T=M-2
    py,px=[star_queue([j for j in jobs if j[0]==sig]) for sig in (0,1)]
    R=T-py-px
    out=random_host(M)
    o=[h.bit_count() for h in out]
    good=[z for z in range(M) if px+1<=o[z]<=T-py]
    rng.shuffle(good)
    for k in range(2,min(8,len(good))+1):
        H=lambda j:j*j//4
        ss=(M-k)*H(k)+k*H(k-1)+H(k)*(R-1)+comb(k,2)
        vals=[]
        for x,y in combinations(good[:k],2):
            c,d,e,f,u,w=categories(out,x,y)
            assert u.bit_count()-w.bit_count()==o[c]-o[d]-1
            vals.append((max(u.bit_count(),w.bit_count()),c,d))
        assert 2*sum(z[0] for z in vals)<=ss
        pair_checks+=len(vals)
        if k==3:
            assert sum(z[0] for z in vals)<=T+R
            if R>=T//2-1:
                assert min(vals)[0]<=R
                triple_tests+=1
        if k==5 and 3*T<=7*R+6:
            assert min(vals)[0]<=R
            five_tests+=1
        if ss<2*comb(k,2)*(R+1):
            v,x,y=min(vals)
            assert v<=R
            fill_pivot(out,x,y,jobs,py,px)
            pivots+=1

def opt_order(out):
    @cache
    def best(S):
        if not S:return (0,-1)
        return max(((out[v]&S).bit_count()+best(S^(1<<v))[0],v)
                   for v in range(len(out)) if S>>v&1)
    S=(1<<len(out))-1
    order=[]
    while S:
        v=best(S)[1]
        order.append(v); S^=1<<v
    return order

shifted=0
for _ in range(800):
    A,B=rng.randrange(1,4),rng.randrange(1,4)
    I,O=rng.randrange(3),rng.randrange(3)
    M=2*(A+B+I+O+1)
    if M>12:continue
    out=random_host(M); order=opt_order(out)
    arc=lambda x,y:bool(out[x]>>y&1)
    for delta in (-1,0,1):
        P=2*I+2*A+delta
        c,d=order[P:P+2]
        assert arc(c,d)
        arms=[]
        for sign,N,idx in [(0,A,order[2*I:P][::-1]),(1,B,order[P+2:M-2*O])]:
            strong=[bool(rng.randrange(2)) for _ in range(N)]
            if (sign==0 and delta==-1) or (sign==1 and delta==1):
                strong[-1]=True
            done=[]
            for j,s in enumerate(strong,1):
                h=(c if s else d) if sign==0 else (d if s else c)
                choices=[v for v in idx[:2*j-int(s)] if v not in done and
                         (arc(v,h) if sign==0 else arc(h,v))]
                assert choices
                done.append(rng.choice(choices))
            arms.append(list(zip(done,strong)))
        L=set(order[:P])-set(v for v,_ in arms[0])
        R=set(order[P+2:])-set(v for v,_ in arms[1])
        inc=lambda v:sum(arc(u,v) for u in L)
        outgoing=lambda v:sum(arc(v,u) for u in R)
        assert inc(c)>=I and inc(d)>=I-int(delta==-1)
        assert outgoing(d)>=O and outgoing(c)>=O-int(delta==1)
        for t,(v,s) in enumerate(arms[0],1):
            assert inc(v)>=I
            deficit=t-1 if delta==-1 and s else t+1 if delta==1 and not s else t
            assert outgoing(v)>=O-deficit
        for t,(v,s) in enumerate(arms[1],1):
            assert outgoing(v)>=O
            deficit=t-1 if delta==1 and s else t+1 if delta==-1 and not s else t
            assert inc(v)>=I-deficit
        shifted+=1
print('pair gap/category checks',pair_checks)
print('explicit labeled queue pivot placements',pivots)
print('qualifying five-good/triple controls',five_tests,triple_tests)
print('shifted full geometry controls',shifted)
