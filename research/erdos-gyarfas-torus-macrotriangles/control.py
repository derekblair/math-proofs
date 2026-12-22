"""Exact connector and lattice controls; no macro gluing/cap search."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
import sys
emit = sys.argv[1:] == ['--shapes']
assert not sys.argv[1:] or emit


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])


def norm(p):
    x,y=p
    return x*x+x*y+y*y


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def rot(p):
    return (-p[1],p[0]+p[1])


def mean(*p):
    return tuple(Fr(sum(z),len(z)) for z in zip(*p))


def angle_orbit(p):
    z = []
    for _ in range(6):
        z.append(p)
        p=rot(p)
    return min(z)


def triangle_key(a,b):
    z=[]
    for _ in range(6):
        z += [(a,b),(sub(b,a),(-a[0],-a[1])),((-b[0],-b[1]),sub(a,b))]
        a,b=rot(a),rot(b)
    return min(z)


def report(*s):
    if not emit:
        print(*s)


A,B,C,D,E,F = (0,0),(1,0),(0,1),(1,-1),(-1,1),(-1,2)
P,Q=mean(A,B,D),mean(A,C,E)
assert (P,Q)==((Fr(2,3),Fr(-1,3)),(Fr(-1,3),Fr(2,3)))
assert norm(sub(P,Q))==1
portal1 = tuple((2*a+b)/3 for a,b in zip(P,Q))
portal2 = tuple((a+2*b)/3 for a,b in zip(P,Q))
assert portal1==(Fr(1,3),0) and portal2==(0,Fr(1,3))
assert [norm(sub(z,Q)) for z in (A,B,D)]==[Fr(1,3),Fr(4,3),Fr(7,3)]
U=mean(A,E,(-1,0))
assert norm(sub(U,A))==Fr(1,3)
V=mean(C,E,F)
assert V==(Fr(-2,3),Fr(4,3))
assert sub(D,B)==sub(E,F) and sub(B,F)==sub(D,E)
assert A==mean(D,E) and C==mean(B,F)
assert [norm(sub(z,V)) for z in (A,B,D)]==[Fr(4,3),Fr(7,3),Fr(13,3)]
assert Fr(20817,10000)**2 > Fr(13,3)
assert Fr(15276,10000)**2 > Fr(7,3)
R=Fr(461,100)
assert Fr(20817+15276,10000)+1 < R
assert 3*R*R < 64 and 4*R*R < 86
report('exact endpoint slots 2 and 3, radius<4.61, size caps 252/378')

V=sorted(p for p in product(range(-10,11),repeat=2) if 0<norm(p)<=85)
orbit = {angle_orbit(p) for p in V}
assert len(V)==312 and len(orbit)==52
assert len({norm(v) for v in V})==32
# Equal norm, but no orientation-preserving lattice rotation matches.
assert norm((1,2)) == norm((2,1)) and angle_orbit((1,2)) != angle_orbit((2,1))
report('lattice side vectors 312, rotation orbits 52, distinct squared lengths 32')

T=set()
D=Counter()
for a,b in product(V,repeat=2):
    c=sub(a,b)
    d=det(a,b)
    if d<=0 or norm(c)>85:
        continue
    if norm(a)*norm(b)*norm(c)*R.denominator**2 > 3*d*d*R.numerator**2:
        continue
    D[d]+=1
    T.add(triangle_key(a,b))
assert sum(D.values())==18000 and len(T)==1026 and max(D)==63
report('oriented accepted triangles 18000, shapes 1026, max determinant 63')
if emit:
    for a,b in sorted(T):
        print(*a,*b,det(a,b),sep='\t')

# Exact tree/root cancellation fixtures in a connected four-macro adjacency.
def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def neg(a):
    return (-a[0],-a[1])


def turn(a,j):
    for _ in range(j):
        a=rot(a)
    return a


def M(j,a):
    return sub(a,turn(a,j))


def solve(j,b):
    x,y=M(j,(1,0)),M(j,(0,1))
    d=det(x,y)
    assert d==3
    u,v=Fr(det(b,y),d),Fr(det(x,b),d)
    return u,v


assert solve(2,(1,0))==(Fr(1,3),Fr(1,3))
assert solve(4,(1,0))==(Fr(2,3),Fr(-1,3))
tri = [(1,2),(1,3),(2,3)] # non-tree pairs; root 0 has three tree edges
checks=0
for js in product((0,2,4),repeat=3):
    if js[0]==0:
        continue
    for a,b in product(((-1,2),(0,1),(2,0)),repeat=2):
        c=solve(js[0],neg(add(M(js[1],a),M(js[2],b))))
        assert all(v.denominator==1 for v in c)
        c=tuple(map(int,c))
        partial=[(0,0) for _ in range(4)]
        for (u,v),j,w in zip(tri,js,(c,a,b)):
            partial[u]=add(partial[u],w)
            partial[v]=sub(partial[v],turn(w,j))
        # On every leaf the unknown tree side closes that triangle.
        # Its root mate is negative of it, namely the old leaf sum.
        root=(0,0)
        for leaf in (1,2,3):
            child_side=neg(partial[leaf])
            assert add(child_side,partial[leaf])==(0,0)
            root=sub(root,child_side)
        assert root==(0,0)
        # Altering one solved component yields the exact root defect.
        mutation=(1,0)
        assert M(js[0],mutation)!=(0,0)
        delta=sub(M(js[0],add(c,mutation)),M(js[0],c))
        assert delta==M(js[0],mutation)
        checks+=1
assert checks==162
report('tree/root exact closure fixtures 162; both nonidentity rotation determinants 3')
