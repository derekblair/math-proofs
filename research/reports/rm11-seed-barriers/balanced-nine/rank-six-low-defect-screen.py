"""Exact rank-six weight-128/144 defect screen; no optimization solver."""
from pathlib import Path
from collections import Counter
from itertools import combinations, combinations_with_replacement
from subprocess import run,check_output
from tempfile import TemporaryDirectory
import json
import numpy as np
root=Path(__file__).resolve().parent

def normalized_weights(exe):
    A={0:{0:{0}}}
    for m in range(1,13):
        A[m]={}
        for r in range(min(8,m-1)+1):
            if 1<<r < m:continue
            O=check_output([exe,str(m),str(r)],text=True).splitlines()
            values=[s for s in O if not s.startswith(('rank ','energy ','candidate '))]
            assert len(values)==1
            A[m][r]={int(v) for v in values[0].split()}
    return A

def scalar(A):
    Q={k:{r:{v//4 for v in S} for r,S in f.items() if r<=6} for k,f in A.items()}
    rem=[]
    for wt,budget in ((128,80),(144,100)):
        for m in range(0,13,2):
            for t in range(2,budget//2-m,2):
                if (t+m)%4:continue
                if wt==144 and t==2:continue
                for w in range(t//2+1):
                    z=t-2*w;n=z+w;h=108-m//2+3*z//2
                    if n*m<64:continue
                    ranks=set()
                    for rr,V in A[m].items():
                        if h not in V or rr<2:continue
                        if rr<8 and (w%2 or 64-(1<<(rr-2))>16+2*w):continue
                        if not any(n in D and r<=rr-2<=min(6,r+m-k)
                            for k in range(1,m+1) for r,D in Q[k].items()):continue
                        ranks.add(rr)
                    if ranks:rem.append((wt,m,t,z,w,h,t and tuple(sorted(ranks))))
    assert Counter(r[0] for r in rem)=={128:6,144:45}
    return rem

def hist(line):
    n,m,r,h,w,*D=tuple(map(int,line.split()[1:]))
    return n,m,r,h,w,dict(zip(D[::2],D[1::2]))

def verify_small(exe, cases):
    a=[]
    for k in (8,10):
        for line in check_output([exe,str(k)],text=True).splitlines():
            if line.startswith('hist '):
                n,m,r,h,*D=map(int,line.split()[1:])
                a.append((m,r,h,dict(zip(D[::2],D[1::2]))))
    for m,r,h,w in cases:
        relevant=[D for j,k,l,D in a if (j,k,l)==(m,r,h)]
        assert relevant
        for D in relevant:
            if max(D)>18+3*w or D.get(0,0)>4*(16+2*w):continue
            if m==8:
                assert (r,h,w)==(6,116,16) and D=={0:192,12:56,52:8}
                # At least 48 sectors contain zeros, saturating the
                # bound. Equality forces every other sector to have s=2.
                zero_s={s for s in range(-w,w+1,2) if any(y==3*s for y in (-6,2,10,18))}
                assert zero_s=={-2,6}
                assert all(not ({12,52}&{abs(y-3*s) for y in (-6,2,10,18)}) for s in zero_s)
                assert 52 not in {abs(y-6) for y in (-6,2,10,18)}
            else:
                assert D=={0:126,12:120,40:10}
                # Every sector containing a zero must be wholly zero.
                assert all(not ({12,40}&{abs(y-3*s) for y in (-6,2,10,18)}) for s in (-2,6))
                assert D[0]%4
    print('Defects 0 through 10 excluded:',len(cases),'nonempty lift cases')

def model(m,w,dic):
    rhs=(64,8*w,64*w,m,*dic.values())
    mat=set()
    for s in range(-w,w+1,2):
        for samples in combinations_with_replacement((-6,2,10,18),4):
            n=Counter(abs(x-3*s) for x in samples)
            if any(x not in dic or k>dic[x] for x,k in n.items()):continue
            mat.add((1,s,s*s,sum(a in (2,10) for a in samples),*(n[x] for x in dic)))
    return mat,rhs

def verify_twelve(exe,cases):
    # Independently compare the source list with the regenerated cases.
    P=(root/'rank-six-m12-lift-filter.cpp').read_text()
    q=P.split('const int cases[][4]=',1)[1].split(';',1)[0]
    listed={tuple(a) for a in json.loads(q.replace('{','[').replace('}',']'))}
    assert listed==cases
    out=check_output([exe,'12'],text=True).splitlines()
    histograms=[hist(x) for x in out if x.startswith('hist ')]
    certs=json.loads((root/'rank-six-m12-lift-certs.json').read_text())
    assert len(histograms)==len(certs)==16
    needs=False
    for (n,m,r,h,w,D),c in zip(histograms,certs):
        assert (m,r,h,w) in listed
        if c is None:
            assert not needs and (m,r,h,w)==(12,8,129,9)
            assert D=={3:64,9:108,15:72,25:12} and n==3
            needs=True;continue
        X,e=model(m,w,D)
        assert len(c)==len(e) and all(sum(a*b for a,b in zip(c,t))>=0 for t in X)
        assert sum(a*b for a,b in zip(c,e))<0
    assert needs
    targets=[tuple(map(int,x.split()[1:])) for x in out if x.startswith('target ')]
    assert targets==[(7,56,192,0),(7,24,224,0),(3,28,224,0)]
    check_phases(targets)
    print('Defect count 12 excluded: fifteen exact separators plus 432 phase checks')

def check_phases(targets):
    N=256;x=np.arange(N)
    H=np.array([[(-1)**((a&b).bit_count()%2) for b in range(N)] for a in range(N)],dtype=np.int64)
    base=(0,)+tuple(1<<i for i in range(8))
    for a,b,c,sig in targets:
        assert sig==0
        S=base+(a,b,c)
        h=(H[list(S)].sum(0)+1)%3-1
        W=h@H
        assert int((h!=0).sum())==129 and Counter(abs(W))=={3:64,9:108,15:72,25:12}
        P=[u for u in range(1,N) if ((abs(W)==3)==(abs(W[x^u])==3)).all()]
        count=Counter()
        for u,v in combinations(P,2):
            if not u<v<(u^v):continue
            if any(tuple(sorted(abs(W[list((z,z^u,z^v,z^u^v))])))!=(9,9,9,25) for z in S):continue
            C0=[z for z in range(N) if z==min(z,z^u,z^v,z^u^v)]
            for s,t in ((1,1),(1,-1),(-1,1),(-1,-1)):
                M=np.array([int(W[z])+s*int(W[z^u])+t*int(W[z^v])+s*t*int(W[z^u^v]) for z in C0])
                E=int(M@M)
                assert E!=16*1728
                count[E]+=1
        assert count=={16*1920:108,16*2496:36}

with TemporaryDirectory() as td:
    executables={}
    for name in ('radical-weight-energy-by-rank','rank-six-small-defect-lift-hist','rank-six-m12-lift-filter'):
        exe=str(Path(td)/name);executables[name]=exe
        run(['c++','-std=c++20','-O3',str(root/(name+'.cpp')),'-o',exe],check=True)
    candidates=scalar(normalized_weights(executables['radical-weight-energy-by-rank']))
    small={(m,r,h,w) for _,m,_,_,w,h,rr in candidates if m<=10 for r in rr}
    twelve={(m,r,h,w) for _,m,_,_,w,h,rr in candidates if m==12 for r in rr}
    assert {(t,z,w) for _,m,t,z,w,h,rr in candidates if h==129 and w==9}=={(36,18,9)}
    verify_small(executables['rank-six-small-defect-lift-hist'],small)
    verify_twelve(executables['rank-six-m12-lift-filter'],twelve)
