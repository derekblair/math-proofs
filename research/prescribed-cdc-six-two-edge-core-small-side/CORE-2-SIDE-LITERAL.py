#!/usr/bin/env python3
from itertools import product
from pathlib import Path
from EDGE_SMALL_LITERAL import read,decode,labels,col,code,pai
import sys
def base_profiles(a,b,ls,rs):
    out=set()
    for x,y in product(decode(a,len(ls)),decode(b,len(rs))):
        f=[0]*6
        for i,u in zip(ls,x):f[i]=col[0][u]
        for i,u in zip(rs,y):f[i]=col[1][u]
        out.add(tuple(f));out.add(tuple((0,1,3,2)[u] for u in f))
    return out
def step(f,r,t):
    ans=[0]*16
    for x,y in product(f,decode(t,len(r))):
        w=[col[0][v] for v in x]
        for i,c in zip(r,y):w[i]^=col[1][c]
        assert w[0]^w[1]^w[2]^w[3]^w[4]^w[5]==1
        for pal in [(0,1,2,3),(0,1,3,2)]:
            nr=sum(pal[w[i]]<<(2*i) for i in range(5))
            ans[nr>>6]|=1<<(nr&63)
    return ans
def join(a,b):
    t={(min(4,x+z,1+y+w),min(4,y+w,1+x+z)) for (x,y),(z,w) in product(code[a],code[b])}
    m=frozenset(p for p in t if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in t))
    return pai[m]
def sub(m,markers):return sum((m>>i&1)<<j for j,i in enumerate(markers))
def rs(p,q,ls,rs,mid,ts):
    return [join(join(p[sub(g,ls)],q[sub(g,rs)]),mid[sub(g,ts)]) for g in range(1,32)]
def main():
    D=read(sys.argv[1]);D[1]=[(1,[pai[frozenset([(0,1)])],pai[frozenset([(1,0)])]])]
    use={s:list(product(D[len(labels(s))],D[len(labels(s^63))])) for s in (3,7)}
    seen={}
    n=0
    for row in Path(sys.argv[2]).read_text().splitlines():
        head,*data=row.split(); line=[head]+data
        s,k,t,j=map(int,line[:4]);d=list(map(lambda x:int(x,16),line[4:]))
        (a,ca),(b,cb)=use[s][k]
        l,r=labels(s),labels(s^63)
        if (s,k) not in seen:seen[s,k]=base_profiles(a,b,l,r)
        o=labels(t);g,cg=D[len(o)][j]
        assert step(seen[s,k],o,g)+rs(ca,cb,l,r,cg,o)==d
        n+=1
    print('literal physical color and cap middle-graft fixtures',n)
if __name__=='__main__': main()
