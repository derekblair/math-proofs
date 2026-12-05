"""Check recursive dyadic-cover certificates over Q[z]/(z^2+z+1)."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import sys

Z=(F(0),F(0)); I=(F(1),F(0)); U=(F(0),F(1))
pow_z=(I,U,(F(-1),F(-1)))
P=None
SIDE=2
def scalar(x):
    if P is None:return x
    if isinstance(x,int):return x%P
    return x.numerator*pow(x.denominator,-1,P)%P
def canon(x,y):return scalar(x),scalar(y)
bad=set()
norm_nums=set()
def add(x,y): return canon(x[0]+y[0],x[1]+y[1])
def neg(x): return canon(-x[0],-x[1])
def diff(x,y): return canon(x[0]-y[0],x[1]-y[1])
def mul(x,y):
    a,b=x;c,d=y
    return canon(a*c-b*d,a*d+b*c-b*d)
def track(n):
    n=abs(n); assert n
    p=2
    while p*p<=n:
        if n%p==0:
            bad.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:bad.add(n)
def inverse(x):
    a,b=x
    g=a*a-a*b+b*b
    if P is not None:
        c=pow(scalar(g),-1,P)
        return canon(c*(a-b),-c*b)
    assert g
    norm_nums.add(g.numerator)
    track(g.numerator);track(g.denominator)
    return ((a-b)/g,-b/g)

def base(n):
    edges=( [(u,v) for u in range(3) for v in range(3,6)] if n==6 else
            sorted((u,u^b) for u in range(8) for b in (1,2,4) if u<(u^b)) )
    c=[u for u in range(n)]
    chords={}
    for u,v in edges:
        if c[u]==c[v]: chords[u,v]=len(chords)
        else:
            a,b=c[u],c[v]
            c=[a if z==b else z for z in c]
    return set(edges),chords

def restrict(rows,h):
    i=next(i for i,t in enumerate(h) if t!=Z)
    assert rows[i] is None
    for j,r in enumerate(rows):
        assert r is None or h[j]==Z
    f=inverse(h[i])
    h=tuple(mul(f,t) for t in h)
    out=[None if row is None else tuple(diff(x,mul(row[i],y)) for x,y in zip(row,h)) for row in rows]
    out[i]=h
    return tuple(out)

def verify_file(f):
    nodes={};roots={}
    for line in Path(f).read_text().splitlines():
        k,*rest=line.split()
        x=list(map(int,rest))
        if k=='root':
            n,q,i=x;assert q not in roots
            roots[q]=(n,i)
        else:
            assert k=='node'
            i,m,*others=x
            assert i not in nodes and (len(others)-m)%3==0
            vv=tuple(others[:m])
            trip=list(zip(*[iter(others[m:])]*3))
            links={(a,b):to for a,b,to in trip}
            assert len(links)==len(trip)
            nodes[i]=(vv,links)
    n=next(iter(roots.values()))[0]
    edges,chords=base(n);r=len(chords)
    assert n in (6,8) and set(roots)==set(range(3**r))
    stats=set();claimed=[]
    for q,(n1,root) in sorted(roots.items()):
        assert n1==n
        b=tuple((q//3**i)%3 for i in range(r))
        first=next((i for i in range(r) if b[i]),None)
        empty=(None,)*r
        nontrivial=empty if first is None else restrict(empty,tuple(I if j==first else Z for j in range(r)))
        rows=(empty,)+(nontrivial,)*(SIDE-1)
        seen=set()
        def visit(node,rows):
            assert node in nodes
            pair=(node,rows)
            if pair in seen:return
            seen.add(pair);stats.add(node)
            walk,link=nodes[node]
            assert len(walk)-1 in (4,8,16,32) and walk[0]==walk[-1]
            coeff=[]
            for R in rows:
                coeff.append([tuple((I if i==j else Z) if row is None else (neg(row[j]) if R[j] is None else Z)
                                    for j in range(r)) for i,row in enumerate(R)])
            states=[(walk[0],0,((Z,)*r,)*SIDE)]
            for u,v in zip(walk,walk[1:]):
                k=(min(u,v),max(u,v));assert k in edges
                _,e,f=states[-1]
                if k in chords:
                    i=chords[k]
                    if u>v:e=(e-b[i])%3
                    op=add if u<v else diff
                    f=tuple(tuple(op(x,mul(pow_z[(side*e)%3],y)) for x,y in zip(block,coeff[side][i]))
                            for side,block in enumerate(f))
                    if u<v:e=(e+b[i])%3
                states.append((v,e,f))
            assert states[0]==states[-1], (n,q,node,'closure')
            actual={}
            for j,i in combinations(range(len(states)-1),2):
                u,e,f=states[i];v,g,h=states[j]
                if (u,e)!=(v,g):continue
                d=tuple(tuple(diff(x,y) for x,y in zip(F,H)) for F,H in zip(f,h))
                assert any(x!=Z for row in d for x in row), (n,q,node,'collision')
                assert (i,j) in link, (n,q,node,'missing branch',i,j)
                actual[i,j]=tuple(restrict(R,D) if any(x!=Z for x in D) else R for R,D in zip(rows,d))
            assert set(link)==set(actual), (n,q,node,'extra branch')
            for p,row in actual.items(): visit(link[p],row)
        visit(root,rows)
        claimed.append(len(seen))
    assert stats==set(nodes)
    print('base',n,'quotient vectors',len(roots),'nodes',len(nodes),'checked pairs',sum(claimed),'max per vector',max(claimed))
args=sys.argv[1:]
if args and args[0] in ("--field","--three"):
    if args[0]=="--three":SIDE=3
    P=int(args[1]);args=args[2:]
    if P%3==1:
        w=next(x for x in range(2,P) if (x*x+x+1)%P==0)
        pow_z=(I,(w,0),(w*w%P,0))
    else:
        assert P%3==2
        pow_z=(I,U,canon(-1,-1))
for file in args or ("cover6.txt","cover8.txt"): verify_file(file)
if P is None:print("bad rational primes:",sorted(bad),"max pivot norm numerator:",max(norm_nums))
else:print("verified finite characteristic",P)
