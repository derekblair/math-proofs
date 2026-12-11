"""Exact stabilizer reduction for candidate zero planes, optionally dump representatives."""
from itertools import combinations
from pathlib import Path
import runpy
import sys

mod=runpy.run_path(str(Path(__file__).with_name('radical-rank-two-signed-code.py')))
unpack,code,matching,verify=(mod[k] for k in ('unpack','code','matching','verify'))
ROWS=((19,21,25,35,37,41,67,69),(19,37,56,62,73,84,94,103))
def parity(x):
    return x.bit_count()&1

def signed_inverse(X,s,z):
    y=sum(1-2*(parity(x&z)^(s>>i&1)) for i,x in enumerate(X))
    return (y+1)%3-1

def spatial(X,s,p,h):
    b=X[p[0]]
    A=[X[p[i]]^b for i in range(1,9)]
    c=parity(s&((1<<0)^(1<<p[0])))
    ell=sum((c^parity(s&((1<<i)^(1<<p[i]))))<<(i-1) for i in range(1,9))
    for i,x in enumerate(X):
        image=b
        for j,a in enumerate(A):
            if x>>j&1:image^=a
        assert image==X[p[i]]
        assert ((s>>i^s>>p[i])&1)==(c^parity(ell&x))
    out=tuple(sum(parity(a&z)<<i for i,a in enumerate(A))^ell for z in range(256))
    assert sorted(out)==list(range(256))
    assert all(h[out[z]]==(-1)**(c^parity(b&z))*h[z] for z in range(256))
    return out

def census(rows):
    X,s=unpack('inverse match (15) '+' '.join(map(str,rows)))
    C=code(X,s)
    h=tuple(signed_inverse(X,s,z) for z in range(256))
    Z={i for i,v in enumerate(h) if v==0}
    group=1
    generators=[]
    for a in range(16):
        k=1
        base=tuple((i,i) for i in range(a))
        for b in range(a+1,16):
            p=matching(C,C,base+((a,b),))
            if p is None:continue
            verify(C,C,p)
            generators.append(spatial(X,s,p,h))
            k+=1
        group*=k
    planes={(a,b,c,a^b^c) for a,b,c in combinations(sorted(Z),3) if a^b^c>c and a^b^c in Z}
    total=len(planes)
    orbits=[]
    for P in sorted(planes):
        if P not in planes:continue
        planes.remove(P)
        todo=[P]
        for Q in todo:
            for g in generators:
                R=tuple(sorted(g[i] for i in Q))
                if R in planes:
                    todo.append(R)
                    planes.remove(R)
        assert group%len(todo)==0
        orbits.append((P,len(todo)))
    assert not planes and sum(n for _,n in orbits)==total
    return group,total,orbits

def spectra(rows):
    X,s=unpack('inverse match (15) '+' '.join(map(str,rows)))
    h=tuple(signed_inverse(X,s,z) for z in range(256))
    G=tuple(sum(v*(1-2*parity(x&z)) for z,v in enumerate(h)) for x in range(256))
    assert set(map(abs,G))=={4,12}
    return h,G

if __name__=='__main__':
    for i,rows in enumerate(ROWS):
        order,total,o=census(rows)
        assert (order,total,len(o))==[(576,32946,170),(1920,32850,40)][i]
        print(i,order,total,len(o))
