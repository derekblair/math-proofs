"""Constant-state exact connectivity transfer for every m>=6."""
from collections import Counter, defaultdict
from itertools import combinations
from sys import argv

OFF=(-1,0,1,2)
CHOICES=tuple(combinations(OFF,2))
UNITS=tuple(range(5))
SPECIAL=(5,6,7) # R_0, R_1, R_(m-1)
INIT=((),(),0)

def extend(st, a, b, dying, flux, finish=False):
    ds, pairs, J=st
    d=dict(ds)
    da,db=d.get(a,0),d.get(b,0)
    if max(da,db)==2:return
    d[a]=da+1
    d[b]=db+1
    if any(d.get(j,0)!=2 for j in dying):return
    match=dict(pairs)
    match.update((y,x) for x,y in pairs)
    if da==db==1 and match[a]==b:
        if not finish or len(match)!=2:return
        match={}
    else:
        if finish:return
        x,y=a,b
        if da==1:
            x=match.pop(a)
            del match[x]
        if db==1:
            y=match.pop(b)
            del match[y]
        assert x!=y
        match[x]=y
        match[y]=x
    return (tuple(sorted((j,dj) for j,dj in d.items() if j not in dying)),
            tuple(sorted((x,y) for x,y in match.items() if x<y)), J+flux)

def remap(st, f):
    ds, pairs, J=st
    return (tuple(sorted((f(j),d) for j,d in ds)),
            tuple(sorted(tuple(sorted((f(a),f(b)))) for a,b in pairs)),J)

# Both boundary gadgets are independent of length after normalization.
M=6
last=[max((j-r)%M for r in OFF) for j in range(M)]
dying=[tuple(j for j in range(M) if last[j]==i) for i in range(M)]
norm={0:5,1:6,5:7,2:-1,3:0,4:1}
denorm={v:k for k,v in norm.items()}

def boundary(v, pos):
    for i in pos:
        nxt=defaultdict(int)
        for st,w in v.items():
            for r,s in CHOICES:
                a,b=i+r,i+s
                x=extend(st,a%M,b%M,dying[i],a//M+b//M,i==M-1)
                if x is not None:nxt[x]+=w
        v=nxt
    return v

def prefix():
    return {remap(st,norm.__getitem__):v for st,v in boundary({INIT:1},range(3)).items()}

def suffix(st):
    v=boundary({remap(st,denorm.__getitem__):1},range(3,6))
    assert all(not a and not b for a,b,J in v)
    return tuple(v.get(((),(),j-1),0) for j in UNITS)

def transitions(st):
    v=Counter()
    for r,s in CHOICES:
        x=extend(st,r,s,(-1,),0)
        if x is not None:v[remap(x,lambda j:j-1 if j<5 else j)]+=1
    return v

def table():
    init=prefix()
    S=list(sorted(init))
    K={s:i for i,s in enumerate(S)}
    rows=[]
    for s in S:
        row=[]
        for t,w in sorted(transitions(s).items()):
            if t not in K:
                K[t]=len(S)
                S.append(t)
            row.append((K[t],w))
        rows.append(tuple(row))
    return S, rows, [init.get(s,0) for s in S], [suffix(s) for s in S]

def advance(v,T):
    f=[0]*len(T)
    for i,a in enumerate(v):
        if a:
            for j,t in T[i]:f[j]+=a*t
    return f

def obs(v,end,j):
    return sum(a*b[j] for a,b in zip(v,end))

COEFF=(-1,-2,-3,-1,1,4,2,1)
def check_recurrence(T,v,end):
    vs=[v]
    for _ in COEFF:vs.append(advance(vs[-1],T))
    residual=[vs[-1][j]-sum(c*a[j] for c,a in zip(COEFF,vs)) for j in range(len(T))]
    # Cayley-Hamilton for this explicit finite integer matrix upgrades
    # these dim(T) exact zeroes to all nonnegative powers.
    nonzero=sum(x!=0 for x in residual)
    for h in range(len(T)):
        assert obs(residual,end,2)==0,(h,obs(residual,end,2))
        residual=advance(residual,T)
    return nonzero

if __name__=="__main__":
    S,T,v,end=table()
    print("states",len(S),"triples",sum(map(len,T)),"initial_support",sum(w>0 for w in v))
    print("observable-annihilation residual support",check_recurrence(T,v,end))
    mmax=int(argv[1]) if len(argv)>1 else 20
    import importlib
    early=[]
    for m in (4,5):
        spec,_=importlib.import_module('strip-transfer').spectrum(m)
        row=tuple(sum(z for (k,w),z in spec.items() if w==j) for j in UNITS)
        early.append(row[2]);print(m,*row)
    assert early==[38,92]
    vcheck=v
    for _ in range(8):
        early.append(obs(vcheck,end,2))
        vcheck=advance(vcheck,T)
    for start in (0,1):
        assert early[start+8]==sum(c*early[start+j] for j,c in enumerate(COEFF))
    for m in range(6,mmax+1):
        row=tuple(obs(v,end,j) for j in UNITS)
        if m<=25:
            spec,_=importlib.import_module('strip-transfer').spectrum(m)
            assert row==tuple(sum(z for (k,w),z in spec.items() if w==j) for j in UNITS)
        print(m,*row)
        v=advance(v,T)
