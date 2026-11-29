"""Independently check an exact collision certificate, recomputing suffix powers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

D = 1

def exp(v): return v if D == 0 else v % D
def shifts(): return range(-2, 3) if D == 0 else range(D)
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json
import sys

def pack(C):return tuple(sorted((i,v) for i,v in C.items() if v))
def diff(a,b):
    C=Counter(dict(a));C.subtract(dict(b));return pack(C)
@lru_cache(maxsize=4096)
def hnf(rows):
    v=sorted({p for row in rows for p,a in row})
    if not v:return ()
    H=hermite_normal_form(Matrix([[dict(r).get(a,0) for a in v] for r in rows]).T)
    return tuple(tuple((p,int(H[j,i])) for j,p in enumerate(v) if H[j,i]) for i in range(H.cols))
def rem(H,p):
    C=Counter(dict(p))
    for row in reversed(H):
        a,b=row[-1];assert b>0
        w=C.get(a,0)//b
        if w:
            for j,x in row:C[j]-=w*x
    return pack(C)
def states(k,start,word):
    pref=[(0,start,())];e=start;y_data=[]
    for i,t in enumerate(word):
        assert t in (0,1,2)
        s=1-2*(i%2)
        new=e+s*(0,1,k)[t]
        if t==2:y_data.append((e if s>0 else new,s))
        # Each y step's contribution is acted on once by each later y step,
        # with the inverse also applying T^-1 to its own translation.
        p=0;C=Counter()
        for a,s1 in reversed(y_data):
            C[a,exp(p+(0 if s1>0 else -1))]+=s1
            p+=s1
        pref.append(((i+1)%2,new,pack(C)))
        e=new
    return pref
def verify(k,fn):
    d=json.loads(Path(fn).read_text());L={};span=0;cnt=Counter()
    def visit(i,H):
        nonlocal span
        assert 0<=i<len(d)
        if i in L:
            assert L[i]==H
            return
        L[i]=H
        row=d[i]
        if row[0]=="augmentation-parallel":
            _,s=row
            assert k==0
            Q=[]
            for relation in H:
                C=Counter()
                for (e,_),value in relation:C[e,0]+=value
                Q.append(pack(C))
            assert not rem(hnf(tuple(Q)),(((s,0),1),))
            cnt["parallel"]+=1
            return
        if row[0]=="parallel":
            _,s,a,b=row
            assert a!=b
            p=states(k,s,[a])[-1];q=states(k,s,[b])[-1]
            assert p[:2]==q[:2] and not rem(H,diff(p[2],q[2]))
            cnt['parallel']+=1
            return
        e,w,links=row
        assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
        cnt[str(len(w))]+=1
        p=states(k,e,w)
        assert p[0][:2]==p[-1][:2] and not rem(H,diff(p[-1][2],p[0][2]))
        ob=set()
        for (u,a,x),(v,b,y) in combinations(p[:-1],2):
            if u!=v:continue
            span=max(span,abs(a-b))
            if a!=b:continue
            f=diff(x,y)
            assert f
            if f[0][1]<0:f=tuple((a,-v) for a,v in f)
            ob.add(f)
        assert len(ob)==len(links)
        for f,j in zip(sorted(ob),links):
            z=rem(H,f)
            assert z
            q=tuple(tuple(((u,exp(v+t)),x) for (u,v),x in (f if D==0 else z)) for t in shifts())
            K=hnf(H+q)
            assert K!=H
            visit(j,K)
    visit(0,())
    assert set(range(len(d)))==set(L)
    print(k,len(d),span,dict(sorted(cnt.items())))
if __name__=='__main__':
    D,k=map(int,sys.argv[1:3])
    assert D>=0
    verify(k,sys.argv[3] if len(sys.argv)>3 else f"cyclic-strip-{D}-{k}.json")
