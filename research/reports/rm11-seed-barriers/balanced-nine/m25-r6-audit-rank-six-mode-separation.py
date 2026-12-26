"""Exact certify candidate moment separators; SciPy only proposes directions."""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
from sys import argv

K, bp, jp, mode, *rest=argv[1:]
K=int(K)
src=Path(bp).read_text().split()
assert src[0]=='rep' and len(src)==129
F=list(map(int,src[1:65]))*2
A=list(map(int,src[65:]))+[0]*64
chi=lambda a,b: 1-2*((a&b).bit_count()&1)
assert A==[sum(f*chi(x,y) for x,f in enumerate(F)) for y in range(128)]
positive={6,-2,-10,-18}
sgn=lambda x: int(x in positive)-int(-x in positive)
dot=lambda a,b: sum(x*y for x,y in zip(a,b,strict=True))

@lru_cache(None)
def ray(z,h):
    e=1-2*h
    rows=[]
    for y in range(128):
        u=y^z
        if y>=u:
            continue
        c=Counter((chi(x,z)==e,f*chi(x,y)) for x,f in enumerate(F) if f)
        rows.append((A[y],A[u],c))
    assert len(rows)==64
    return rows

def build(q,z,h,p,a):
    n=K-p; b=q-a; s0=p-a; s1=n-b; e=1-2*h
    target=(64*p,64*n,8*p,64*s0,64*s1)
    rows=[]
    for ay,by,N in ray(z,h):
        fa,fb=(ay+e*by)//2,(ay-e*by)//2
        assert fa+fb==ay and e*(fa-fb)==by
        row=set()
        for j in range(max(0,s0-N[True,-1]),a+min(s0,N[True,1])+1):
            for k in range(max(0,s1-N[False,-1]),b+min(s1,N[False,1])+1):
                c,d=2*j-p,2*k-n
                s=sgn(ay-3*(c+d))
                if s and sgn(by-3*e*(c-d))==e*s:
                    row.add((c*c,d*d,s*c,fa*c,fb*d))
        assert row
        rows.append(sorted(row))
    return target,rows

def ticks(w,t,rows):
    mins=[]; maxs=[]
    for row in rows:
        vals=[dot(w,v) for v in row]
        mins.append(min(vals));maxs.append(max(vals))
    return sum(mins),dot(w,t),sum(maxs)

modes={}
for l in Path(jp).read_text().splitlines():
    ints=tuple(map(int,l.split()))
    key=ints[:5]
    assert key==ints[5:10] and key not in modes and ints[10]>0
    modes[key]=build(*key)

if mode=='check':
    seen=set()
    for file in rest:
        for l in Path(file).read_text().splitlines():
            tag,k,q,z,h,p,a,*v=l.split()
            assert tag=='separate' and int(k)==K
            key=tuple(map(int,(q,z,h,p,a)))
            w=tuple(map(int,v[:5]))
            bounds=tuple(map(int,v[5:]))
            assert key not in seen
            seen.add(key)
            lo,t,hi=ticks(w,*modes[key])
            assert (lo,t,hi)==bounds and (t<lo or hi<t)
    print(f'Independently checked {len(seen)} exact certificates over {len(modes)} modes.')
elif mode=='check-lattice':
    seen=set()
    for file in rest:
        for l in Path(file).read_text().splitlines():
            tag,k,q,z,h,p,a,d,*v=l.split()
            assert tag=='lattice' and int(k)==K
            key=tuple(map(int,(q,z,h,p,a)))
            assert key not in seen
            seen.add(key)
            d=int(d)
            assert d==0 or d>1
            w=tuple(map(int,v[:5]))
            expect=tuple(map(int,v[5:]))
            rem=lambda x: x%d if d else x
            target,rows=modes[key]
            residue=0
            for row in rows:
                vals={rem(dot(w,a)) for a in row}
                assert len(vals)==1
                residue=rem(residue+vals.pop())
            required=rem(dot(w,target))
            assert (residue,required)==expect and residue!=required
    print(f'Independently checked {len(seen)} lattice certificates over {len(modes)} modes.')
elif mode=='lattice':
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form
    for key,(target,rows) in modes.items():
        base=tuple(sum(row[0][i] for row in rows) for i in range(5))
        delta=tuple(t-u for t,u in zip(target,base,strict=True))
        ds=sorted({tuple(a-b for a,b in zip(v,row[0],strict=True))
                   for row in rows for v in row[1:]})
        if not ds:
            assert not any(delta), (key, 'NO_DIFFERENCES', delta)
            continue
        H=hermite_normal_form(Matrix(ds).T)
        # Solve the exact integer lattice basis equations, find a dual
        # certificate, and verify the original lists rather than trusting HNF.
        t=Matrix(delta)
        try:
            xc,_=H.gauss_jordan_solve(t)
        except ValueError:
            u=next((r for r in H.T.nullspace() if (r.T*t)[0]),None)
            assert u is not None
            d=1
            for x in u: d=__import__('math').lcm(d,int(x.q))
            w=tuple(int(d*x) for x in u)
            assert all(dot(w,v)==0 for v in ds) and dot(w,delta)!=0
            print('lattice',K,*key,0,*w,dot(w,base),dot(w,target),flush=True)
            continue
        if all(x.q==1 for x in xc):
            continue
        i=next(i for i,x in enumerate(xc) if x.q!=1)
        ei=Matrix([int(j==i) for j in range(H.cols)])
        u,params=H.T.gauss_jordan_solve(ei)
        u=u.subs({p:0 for p in params})
        d=1
        for x in u: d=__import__('math').lcm(d,int(x.q))
        w=tuple(int(d*x) for x in u)
        assert 1<d and all(dot(w,v)%d==0 for v in ds) and dot(w,delta)%d!=0
        print('lattice',K,*key,d,*w,dot(w,base)%d,dot(w,target)%d,flush=True)
elif mode=='search':
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog
    for key,(target,rows) in modes.items():
        Arows=[]; Acols=[]; V=[]
        ii=0
        for j,row in enumerate(rows):
            for v in row:
                for k,a in enumerate(v):
                    if a:
                        Arows.append(ii);Acols.append(k);V.append(-a)
                Arows.append(ii);Acols.append(5+j);V.append(1)
                ii+=1
        mat=coo_matrix((V,(Arows,Acols)),shape=(ii,69)).tocsr()
        lp=linprog(list(target)+[-1]*64,A_ub=mat,b_ub=np.zeros(ii),
                   bounds=[(-1,1)]*5+[(None,None)]*64,method='highs')
        if not lp.success:
            print('optimization unavailable',*key,lp.status,file=__import__('sys').stderr)
            continue
        if lp.fun>=-1e-9:
            continue
        for scale in (32,256,2048,16384,131072):
            w0=tuple(round(scale*float(x)) for x in lp.x[:5])
            g=gcd(*w0)
            if not g:
                continue
            w=tuple(x//g for x in w0)
            lo,t,hi=ticks(w,target,rows)
            if t<lo or hi<t:
                print('separate',K,*key,*w,lo,t,hi,flush=True)
                break
else:raise ValueError(mode)
