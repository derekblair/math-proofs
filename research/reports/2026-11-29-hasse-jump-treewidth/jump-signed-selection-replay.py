#!/usr/bin/env python3
"""Count feasible required bump sets (not orders), with a t log t preorder DP."""
from collections import defaultdict
from importlib.machinery import SourceFileLoader
from itertools import combinations
from pathlib import Path
from random import Random

J=SourceFileLoader("jump",str(Path(__file__).with_name("jump-dp-replay.py"))).load_module()


def add(out,key,data,neg=False):
    w,p=data
    if key in out and out[key][0]>w:
        return
    if key not in out or out[key][0]<w:
        out[key]=(w,[0]*len(p))
    q=out[key][1]
    if len(q)<len(p):
        q.extend([0]*(len(p)-len(q)))
    for i,c in enumerate(p):
        q[i]+= -c if neg else c


def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r


def align(src,dst,tab):
    cur=list(src)
    for u in sorted(set(src)-set(dst)):
        i=cur.index(u)
        del cur[i]
        result={}
        for (rr,a,b),data in tab.items():
            q=rr[:i]+rr[i+1:]
            add(result,(J.compact(q),a[:i]+a[i+1:],b[:i]+b[i+1:]),data,rr[i] not in q)
        tab=result
    for u in sorted(set(dst)-set(src)):
        i=sum(v<u for v in cur)
        cur.insert(i,u)
        result={}
        for (r,a,b),data in tab.items():
            rr=tuple(2*x+1 for x in r)
            aa,bb=a[:i]+(0,)+a[i:],b[:i]+(0,)+b[i:]
            for j in range(2*(max(r,default=-1)+1)+1):
                add(result,(J.compact(rr[:i]+(j,)+rr[i:]),aa,bb),data)
        tab=result
    assert tuple(cur)==dst
    return tab


def join(a,b):
    by=defaultdict(list)
    for (r,i,o),val in b.items():
        by[r].append((i,o,val))
    out={}
    for (r,i,o),(w,p) in a.items():
        for ii,oo,(ww,pp) in by[r]:
            ni,no=tuple(map(sum,zip(i,ii))),tuple(map(sum,zip(o,oo)))
            if max(ni+no,default=0)<=1:
                add(out,(r,ni,no),(w+ww,mul(p,pp)))
    return out


def edge(bag,tab,u,v,weight):
    x,y=bag.index(u),bag.index(v)
    out={}
    for (r,a,b),(w,p) in tab.items():
        if r[x]<r[y]:
            add(out,(r,a,b),(w,p))
        if r[x]==r[y] and a[y]==b[x]==0:
            aa,bb=a[:y]+(1,)+a[y+1:],b[:x]+(1,)+b[x+1:]
            add(out,(r,aa,bb),(w+weight,(0,*p)),True)
    return out


def count(n,weights,order,top=False):
    bags,child,owned=J.decomposition(n,weights,order)
    tabs={}
    leaf={((),(),()):(0,[1])}
    for u in [*order,None]:
        b=bags[u]
        tab=None
        for c in child[u]:
            side=align(bags[c],b,tabs.pop(c))
            tab=side if tab is None else join(tab,side)
        if tab is None:
            tab=align((),b,leaf)
        for x,y in owned[u]:
            tab=edge(b,tab,x,y,weights[x,y] if top else 0)
        tabs[u]=tab
    w,p=tabs[None][(),(),()]
    p=[-x for x in p] if n%2 else p
    assert all(c>=0 for c in p)
    return w,(p+[0]*(n+1-len(p)))[:n+1]


def literal_sets(n,es):
    pred=[0]*n
    for u,v in es:
        pred[v]|=1<<u
    inds={e:1<<i for i,e in enumerate(es)}
    feasible=set()
    def go(used,last,mask):
        if used.bit_count()==n:
            sub=mask
            while True:
                feasible.add(sub)
                if not sub: break
                sub=(sub-1)&mask
            return
        for v in range(n):
            if not ((1<<v)&used) and pred[v]&~used==0:
                go(used|(1<<v),v,mask|inds.get((last,v),0))
    go(0,None,0)
    return feasible


def check(n,src,rng):
    es=J.hasse(n,src)
    feasible=literal_sets(n,es)
    order=list(range(n)); rng.shuffle(order)
    w={e:rng.choice((-7,0,0,5,1<<100)) for e in es}
    totals=[0]*(n+1); opt=[0]*(n+1)
    vals={s:sum(w[e] for i,e in enumerate(es) if (s>>i)&1) for s in feasible}
    best=max(vals.values())
    for s,v in vals.items():
        totals[s.bit_count()]+=1
        if v==best:
            opt[s.bit_count()]+=1
    assert count(n,w,order)==(0,totals)
    assert count(n,w,order,top=True)==(best,opt)


def main():
    rr=Random(14314)
    cases=0
    for n in range(6):
        es=list(combinations(range(n),2))
        for m in range(1<<len(es)):
            check(n,[e for i,e in enumerate(es) if (m>>i)&1],rr)
            cases+=1
    for n in range(6,9):
        for _ in range(24):
            perm=list(range(n)); rr.shuffle(perm)
            check(n,[(perm[u],perm[v]) for u,v in combinations(range(n),2) if rr.random()<0.33],rr)
            cases+=1
    print(f'{cases} exact feasible-subset and weighted-optimum histograms vs all literal orders')


if __name__=='__main__':
    main()
