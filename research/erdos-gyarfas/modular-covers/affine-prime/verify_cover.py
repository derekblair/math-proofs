"""Check recursive dyadic-cover certificates over Q[z]/(z^2+z+1)."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import sys

Z=(F(0),F(0)); I=(F(1),F(0)); U=(F(0),F(1))
pow_z=(I,U,(F(-1),F(-1)))
bad=set()
norm_nums=set()
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def diff(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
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
        rows=empty if first is None else restrict(empty,tuple(I if j==first else Z for j in range(r)))
        seen=set()
        def visit(node,rows):
            assert node in nodes
            pair=(node,rows)
            if pair in seen:return
            seen.add(pair);stats.add(node)
            walk,link=nodes[node]
            assert len(walk)-1 in (4,8,16,32) and walk[0]==walk[-1]
            coeff=[tuple((I if i==j else Z) if row is None else (neg(row[j]) if rows[j] is None else Z)
                         for j in range(r)) for i,row in enumerate(rows)]
            states=[(walk[0],0,(Z,)*r)]
            for u,v in zip(walk,walk[1:]):
                k=(min(u,v),max(u,v));assert k in edges
                _,e,f=states[-1]
                if k in chords:
                    i=chords[k]
                    if u<v:
                        f=tuple(add(x,mul(pow_z[e],y)) for x,y in zip(f,coeff[i]))
                        e=(e+b[i])%3
                    else:
                        e=(e-b[i])%3
                        f=tuple(diff(x,mul(pow_z[e],y)) for x,y in zip(f,coeff[i]))
                states.append((v,e,f))
            assert states[0]==states[-1], (n,q,node,'closure')
            actual={}
            for j,i in combinations(range(len(states)-1),2):
                u,e,f=states[i];v,g,h=states[j]
                if (u,e)!=(v,g):continue
                d=tuple(diff(x,y) for x,y in zip(f,h))
                assert any(x!=Z for x in d), (n,q,node,'collision')
                assert (i,j) in link, (n,q,node,'missing branch',i,j)
                actual[i,j]=restrict(rows,d)
            assert set(link)==set(actual), (n,q,node,'extra branch')
            for p,row in actual.items(): visit(link[p],row)
        visit(root,rows)
        claimed.append(len(seen))
    assert stats==set(nodes)
    print('base',n,'quotient vectors',len(roots),'nodes',len(nodes),'checked pairs',sum(claimed),'max per vector',max(claimed))
for file in sys.argv[1:] or ('cover6.txt','cover8.txt'):
    verify_file(file)
print('bad rational primes:',sorted(bad),'max pivot norm numerator:',max(norm_nums))
