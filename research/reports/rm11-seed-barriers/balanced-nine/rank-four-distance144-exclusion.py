"""Exact certificates for the non-flat distance-144 rank-four half sum."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,runpy
root=Path(__file__).resolve().parent
R=runpy.run_path(str(root/'rank-four-twenty-four-defect-screen.py'))
A,Z,tf,local=R['A'],R['Z'],R['transform'],R['local']


def single_column():
    # Any single-defect sector has only magnitudes 2 and 4, and its
    # low location can be made zero via sign modulation.
    for T in combinations(A,1):
        a,=T
        for w,J in local(a,1):
            if w%2 or abs(J[a]) not in (2,4):continue
            assert 18*w-sum(J[x]**2 for x in A if x!=a)-72>=0
    assert 18*112-1296-72*16==-432


def one_double_column():
    # The two low coefficients can be moved to +4 at 0 and -4 at p
    # by a radical frequency shift and, if needed, a spatial shift.
    # Every row is even; the p=1 half has 8 rows and Jstar sum 4.
    for a in A:
        for b in range(2):
            for w,J in local(a,b):
                if w%2:continue
                j=J[a]
                flat=sum(J[x]**2 for x in A if x!=a)
                assert -5*(flat+j*j)+72*w-16*b*j-128*b>=0
    assert -5*(1296+128)+72*112-16*4-128*8==-144


@lru_cache(None)
def group(T,ph):
    X=set();roots=set()
    for ts in (-1,1):
        for coef in product((-1,0,1),repeat=6):
            s=[0]*16
            for a,v in zip(Z,coef):s[a]=v
            s[T[0]]=ts
            s[T[1]]=ts*ph
            u=[(v+1)%3-1 for v in tf(s)]
            w=sum(v!=0 for v in u)
            if w%2:continue
            J=tf(u)
            if any(abs(J[a]) not in (2,4) for a in T):continue
            div=tuple(36 if a in A and a not in T else 4 for a in range(16))
            assert all(j*j%d==0 for j,d in zip(J,div))
            row=tuple(j*j//d for j,d in zip(J,div))
            X.add(row)
            if w==4:roots.add(row)
    return X,roots


def two_single_columns():
    raw=json.loads((root/'rank-four-distance144-pair-certs.json').read_text())
    certs={(tuple(T),ph,tuple(rt),mode):(m,y) for T,ph,rt,mode,m,y in raw}
    assert len(certs)==len(raw)==180
    checked=set()
    for T in combinations(A,2):
        lhs=tuple(4 if a in A and a not in T else 34 if a in T else 12 if not a else 16 for a in range(16))
        for ph in (-1,1):
            same,roots=group(T,ph)
            opp=group(T,-ph)[0]
            for mode,bank in [('same',[x+(0,1) for x in same]),
                              ('vary',[x+(0,1) for x in same]+[x+(1,1) for x in opp])]:
                for rt in roots:
                    rhs=tuple(a-b for a,b in zip(lhs,rt))+(0 if mode=='same' else 8,15)
                    key=T,ph,rt,mode
                    mod,y=certs[key]
                    assert len(y)==len(rhs)==18 and mod>1
                    assert all(sum(a*b for a,b in zip(y,x))%mod==0 for x in bank)
                    assert sum(a*b for a,b in zip(y,rhs))%mod!=0
                    checked.add(key)
    assert checked==set(certs)
    print('two singleton sectors:',len(checked),'exact modular separators',
          dict(Counter(m for m,y in certs.values())))


if __name__=='__main__':
    single_column()
    one_double_column()
    two_single_columns()
    print('all non-flat distance-144 branches excluded')
