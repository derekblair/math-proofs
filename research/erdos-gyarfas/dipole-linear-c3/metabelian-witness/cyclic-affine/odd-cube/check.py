"""Independent matrix and GF(2) saturation replay for (T^2-I)^3=0."""
import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import lru_cache
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix

R=int(sys.argv[1])
assert R==2
basis=[(e,j) for e in range(3) for j in range(3*R)]
I=eye(len(basis))
T=zeros(len(basis))
for e in range(3):
    for j in range(3*R):
        basis_index=basis.index((e,j))
        grade, residue=divmod(j,R)
        if residue==R-1:
            T[basis.index((e,grade*R)),basis_index]=1
            if grade<2:T[basis.index((e,(grade+1)*R)),basis_index]=1
        else:
            T[basis.index((e,j+1)),basis_index]=1
assert (T**R-I)**3==zeros(len(basis))
assert abs(T.det())==1
@lru_cache(maxsize=None)
def power(t):
    return T**t
def unit(e,j=0):
    return I[:,basis.index((e,j))]
def sparse(col):
    return tuple((i,int(v)) for i,v in zip(basis,col) if v)
rows=json.loads(Path(sys.argv[2]).read_text())
seen={}; kinds=Counter()

def pack(d):
    return tuple(sorted((k,c) for k,c in d.items() if c))
def subtract(a,b):
    t=Counter(dict(a))
    t.subtract(dict(b))
    return pack(t)
def states(e,w):
    data=[]
    yield (0,e,())
    for i,label in enumerate(w):
        sign=(-1)**i
        if label==1:
            e+=sign
        if label==2:
            data.append((e,sign))
        j=0
        f=I[:,0]*0
        for level,sense in reversed(data):
            f+=sense*power(j+(0 if sense>0 else -1))*unit(level)
            j+=sense
        yield (1-i%2,e,sparse(f))

def dense(row, axes):
    t=dict(row)
    assert set(t).issubset(axes)
    return [t.get(x,0) for x in axes]

def contains(H,row,axes=basis):
    if not row:
        return True
    column=Matrix(dense(row,axes))
    return H is not None and hermite_normal_form(Matrix.hstack(H,column))==H
def sat2(H):
    while H.cols:
        N=DomainMatrix.from_Matrix(H).convert_to(GF(2)).nullspace().to_list()
        if not N:return H
        halves=[]
        for r in N:
            col=H*Matrix([int(x) for x in r])
            assert all(x%2==0 for x in col)
            halves.append(Matrix([int(x)//2 for x in col]))
        H2=hermite_normal_form(Matrix.hstack(H,*halves))
        assert H2!=H
        H=H2
    return H
def child(H,row):
    v=Matrix(dense(row,basis))
    c=[power(j)*v for j in range(3*R)]
    return sat2(hermite_normal_form(Matrix.hstack(*([H] if H is not None else []),*c)))
def orbit(H,e,m):
    assert 0<=e<=2 and m==1
    if H is None:
        raise AssertionError("empty augmented lattice")
    Q=Matrix([[sum(H[basis.index((i,j)),k] for j in range(R))
                for k in range(H.cols)] for i in range(3)])
    S=sat2(hermite_normal_form(Q));z=eye(3)[:,e]
    assert S.cols and hermite_normal_form(Matrix.hstack(S,z))==S

def visit(i,H):
    assert 0<=i<len(rows)
    if i in seen:
        assert seen[i]==H
        return
    seen[i]=H
    data=rows[i]
    if data[0]=='commuting':
        assert data==['commuting',0]
        for e in (0,1):
            assert contains(H,sparse((T-I)*(unit(e+1)-unit(e))))
        kinds['commuting']+=1
    elif data[0]=='orbit':
        _,e,m=data
        assert m>1
        raise AssertionError('unexpected orbit leaf')
    elif data[0]=='augmentation-parallel':
        orbit(H,data[1],1)
        kinds['impossible fixed point']+=1
    elif data[0]=='parallel':
        _,e,a,b=data
        assert 0<=e<=2 and {a,b}=={0,2}
        p=list(states(e,[a]))[-1]
        q=list(states(e,[b]))[-1]
        assert p[:2]==q[:2] and contains(H,subtract(p[2],q[2]))
        kinds['parallel']+=1
    else:
        e,w,links=data
        assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
        s=list(states(e,w))
        assert s[0][:2]==s[-1][:2] and all(0<=x[1]<=2 for x in s)
        assert contains(H,s[-1][2])
        ob=set()
        for a,b in combinations(s[:-1],2):
            if a[:2]!=b[:2]:
                continue
            d=subtract(a[2],b[2])
            assert d
            if d[0][1]<0:
                d=tuple((p,-v) for p,v in d)
            ob.add(d)
        assert len(ob)==len(links)
        kinds[f'word {len(w)}']+=1
        for d,j in zip(sorted(ob),links):
            assert not contains(H,d)
            K=child(H,d)
            assert K!=H
            visit(j,K)

visit(0,None)
assert len(seen)==len(rows)==1232
print(R,len(rows),dict(sorted(kinds.items())))
