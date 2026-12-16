"""Verify six-port spectra and joined Hamilton decompositions independently."""
from itertools import combinations
from pathlib import Path
from random import Random
from sys import argv

def edge(u,v):
    return min(u,v),max(u,v)

def path(p):
    return {edge(a,b) for a,b in zip(p,p[1:])}

def components(n,E):
    N=[set() for i in range(n)]
    for a,b in E:N[a].add(b);N[b].add(a)
    X=set(range(n));out=[]
    while X:
        a=min(X);S={a};queue=[a]
        for u in queue:
            for v in N[u]-S:S.add(v);queue.append(v)
        out.append(S);X-=S
    return out

def traversals(n,E,v):
    N=[set() for _ in range(n)]
    for a,b in E:N[a].add(b);N[b].add(a)
    def go(P,left):
        if not left:yield P
        else:
            for u in N[P[-1]]&left:yield from go(P+[u],left-{u})
    yield from go([v],set(range(n))-{v})

def part(u):
    n,s,*B=u
    R=path(list(range(n)));P=path(B[:s])|path(B[s:])
    assert not R&P
    return n,[0,n-1,B[0],B[s-1],B[s],B[-1]],R|P

pairs=list(combinations(range(6),2))
def slot(p,q):
    tail=sorted(set(range(6))-set(p))
    first=min(tail)
    mate=next(b if a==first else a for a,b in q if first in (a,b))
    return 3*pairs.index(tuple(sorted(p)))+tail.index(mate)-1

def local(n,ports,E):
    out=[0]*45
    for a,b in pairs:
        if ports[a]==ports[b]:continue
        t=ports[b]
        for p in traversals(n,E,ports[a]):
            if p[-1]!=t:continue
            cc=components(n,E-path(p))
            if len(cc)!=2:continue
            q=[tuple(i for i,x in enumerate(ports) if i not in (a,b) and x in c) for c in cc]
            if [len(x) for x in q]==[2,2]:
                out[slot((a,b),q)]+=1
    return out

def glue(A,B,perm):
    n,p,F=part(A);m,q,G=part(B)
    q=[q[i] for i in perm]
    E=F|{(u+n,v+n) for u,v in G}|{(u,v+n) for u,v in zip(p,q)}
    assert len(E)==2*(n+m) and all(sum(v in t for t in E)==4 for v in range(n+m))
    c,d=local(n,p,F),local(m,q,G)
    predicted=sum(c[i]*d[j] for i in range(45) for j in range(45)
                  if i//3==j//3 and i!=j)
    both=0
    oriented=0
    for r in traversals(n+m,E,0):
        if r[1]>r[-1] or (0,r[-1]) not in E:continue
        C=path(r)|{(0,r[-1])}
        oriented+=1
        if len(components(n+m,E-C))==1:both+=1
    assert both==2*predicted
    return predicted,oriented

def check(file):
    pts=Path(file).read_text().splitlines()
    i=max(j for j,p in enumerate(pts) if p.startswith('BEST '))
    a,b=([int(x) for x in p.split()[1:]] for p in pts[i+1:i+3])
    perm=[int(x) for x in pts[i+3].split()[1:]]
    expected=int(pts[i].split()[1])
    d,h=glue(a,b,perm)
    assert d==expected
    print('orders',a[0],b[0],'decompositions',d,'ordinary cycles',h)

def sample(folder):
    rng=Random(55473)
    for n in range(6,10):
        lines=Path(folder,f'profiles-{n}.txt').read_text().splitlines()
        for row in rng.sample(lines,min(36,len(lines))):
            a=list(map(int,row.split()))
            inp=a[:2]+a[3:3+n]
            p=local(*part(inp))
            assert p==a[3+n:] and sum(p)==a[2]
    print('144 independent literal local-spectrum samples')

if __name__=='__main__':
    sample(argv[1])
    from importlib.util import spec_from_file_location, module_from_spec
    spec=spec_from_file_location('six_parity',Path(__file__).with_name('parity-rank.py'))
    mod=module_from_spec(spec); spec.loader.exec_module(mod)
    basis={}
    fixtures=[
        ([6,4,1,5,0,3,2,4],22045),
        ([6,3,1,5,2,3,0,4],26307),
        ([6,3,1,5,3,2,0,4],3483),
        ([6,2,1,4,2,0,5,3],14256)]
    for inp,want in fixtures:
        n,p,E=part(inp)
        v,C=mod.constrain(local(n,p,E),p)
        assert v==want and not C
        mod.insert(basis,v)
    assert len(basis)==4
    print('four independent order-six parity fixtures, literal recomputation')
    for f in sorted(Path(argv[1]).glob('join-*.txt')):
        check(f)

    A=[8,4,1,7,3,5,2,0,6,4]
    B=[9,3,1,4,7,2,8,0,6,3,5]
    d,h=glue(A,B,[0,1,2,4,3,5])
    assert (d,h)==(194,822)
    print('mod-four obstruction',d,'decompositions across six distinct ports')
