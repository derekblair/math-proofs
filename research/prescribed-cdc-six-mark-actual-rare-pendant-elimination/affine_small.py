"""Generate a tiny finite fixed-stem affine cover, with no fullrank use."""
from functools import cache
from itertools import permutations
from collections import Counter
from exception import rooted
from k4block import extract
from atlas_transport import decode, I, auto, bij_to
from rank_symmetry import tag_maps
import json,sys

def pair(a,b):
    return tuple(sorted((a,b),key=str))

def flat(t):
    return [t] if isinstance(t[0],int) else flat(t[0])+flat(t[1])

def bx(k):return k.bit_count()%2

@cache
def words(t,c):
    if isinstance(t[0],int):return [(c,)]
    return [a+b for d in (1,2,3) if d!=c for a in words(t[0],d) for b in words(t[1],d^c)]

def basis(cols):
    B={}
    for c in cols:
        while c:
            k=c.bit_length()-1
            if k in B:c^=B[k]
            else:B[k]=c;break
    return B

def annihilator(C,d):
    B=basis(C)
    if len(B)!=d-1:return 0
    none,=set(range(d))-B.keys()
    z=1<<none
    for k in sorted(B):
        z|=(bx(z&B[k])<<k)
    assert z and all(not bx(z&c) for c in C)
    return z

def cert(T,mark_count):
    n=len(flat(T));d=2*(mark_count-1);allmask=(1<<d)-1
    H=flat(T)
    rows=[];B={}
    for w in words(T,1):
        D=[((c<<(2*u))^(c<<(2*v)))&allmask for (u,v),c in zip(H,w)]
        z=annihilator(D,d)
        if not z:continue
        b0=0
        for (u,v),c in zip(H,w):
            k=1 if c!=1 else 2
            b0^=(k<<(2*u))^((k^c)<<(2*v))
        b=1^bx(z&b0)
        vals=(z|(b<<d))
        path=1<<len(rows)
        rows.append((w,z,b))
        while vals:
            k=(vals&-vals).bit_length()-1
            if k==d:
                return [r for i,r in enumerate(rows) if (path>>i)&1]
            if k in B:
                y,p=B[k];vals^=y;path^=p
            else:
                B[k]=vals,path
                break
    raise ValueError('no affine inconsistency for '+str(T))

def tree_block(root,G,L):
    def r(u,p):
        if u in L:return tuple(x-2 for x in L[u])
        return pair(*(r(x,u) for x in G[u] if x!=p))
    return r(root,-1)

def perm(t,m):
    if isinstance(t[0],int):return tuple(sorted(m[u] for u in t))
    return pair(perm(t[0],m),perm(t[1],m))

def extract_models(path):
    M={}
    exceptional=[]
    for ln in open(path):
        G,T,L=decode(ln)
        if sum(x==2 for x in L)==0:
            exceptional.append((G,T,L));continue
        root,gr,lt=extract(G,T,L)
        for op in (False,True):
            H={u:tuple(v for v in range(2,6) if v not in e) if op else e for u,e in lt.items()}
            K=tree_block(root,gr,H)
            M[K]=(4,K)
    assert len(exceptional)==1 and len(M)==4
    G,T,L=exceptional[0]
    A=tag_maps(I[1]);d=[('K4',*v) for _,v in sorted(M.items(),key=lambda p:str(p[0]))]
    for shape,E in zip((3,7),I):
        P=auto(E);Q=bij_to(E)
        words={}
        for a in A:
            f=[(u,Q[a[i]]) for u,i in T]
            cand={rooted(G,[(u,E[p[i]]) for u,i in f],L) for p in P}
            w=min(cand,key=str); words.setdefault(w,(6,w))
        assert len(words)==(4 if shape==3 else 3)
        d.extend((str(shape),*v) for _,v in sorted(words.items(),key=lambda p:str(p[0])))
    return d

if __name__=='__main__':
    cases=[(s,n,T,cert(T,n)) for s,n,T in extract_models(sys.argv[1])]
    print('affine witness counts',Counter((s,len(C)) for s,n,T,C in cases),file=sys.stderr)
    json.dump(cases,sys.stdout,indent=0)
