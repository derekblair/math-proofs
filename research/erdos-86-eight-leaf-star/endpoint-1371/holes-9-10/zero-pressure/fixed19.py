"""Necessary CNF for 9/10 independent hole normal form at 1371."""
from pathlib import Path
from itertools import combinations, product
from collections import defaultdict
from functools import lru_cache
from independent_geometry import moment, accepts
import sys
P=[x.bit_count()%2 for x in range(256)]
L=[[x for x in range(256) if P[x]==s] for s in range(2)]
C=[]; _CNF_VAR_COUNT=0
def fresh():
    global _CNF_VAR_COUNT
    _CNF_VAR_COUNT+=1;return _CNF_VAR_COUNT
F=fresh();T=-F;C.append([T])
def xor(x,y):
    if x==F:return y
    if y==F:return x
    if x==T:return -y
    if y==T:return -x
    if x==y:return F
    if x==-y:return T
    z=fresh(); C.extend([[-x,-y,-z],[-x,y,z],[x,-y,z],[x,y,-z]]);return z
def and_(x,y):
    if x==F or y==F or x==-y:return F
    if x==T or x==y:return y
    if y==T:return x
    z=fresh(); C.extend([[-x,-y,z],[x,-z],[y,-z]]);return z
def or_(x,y):return -and_(-x,-y)
def carry(x,y,z):
    if x in (F,T) or y in (F,T) or z in (F,T):
        x,y,z=sorted([x,y,z],key=lambda a:abs(a)==1)
        assert z in (F,T)
        return and_(x,y) if z==F else or_(x,y)
    w=fresh()
    C.extend([[-x,-y,w],[-x,-z,w],[-y,-z,w],[x,y,-w],[x,z,-w],[y,z,-w]])
    return w
def add(xs,ys):
    r=[];c=F
    for i in range(max(len(xs),len(ys))):
        x=xs[i] if i<len(xs) else F
        y=ys[i] if i<len(ys) else F
        r.append(xor(xor(x,y),c));c=carry(x,y,c)
    return r+[c] if c!=F else r
def total(xs):
    if not xs:return []
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return add(total(xs[:m]),total(xs[m:]))
def bits(xs,t):
    assert 0<=t<1<<len(xs)
    return [x if t>>i&1 else -x for i,x in enumerate(xs)]
def atmost(xs,t):
    assert t>=0
    if t>=len(xs):return
    levels=[T]+[F]*(t+1)
    for x in xs:
        levels=[T]+[or_(levels[j],and_(levels[j-1],x)) for j in range(1,t+2)]
        C.append([-levels[-1]])
        levels[-1]=F
def exact_small(xs,t):
    atmost(xs,t)
    C.extend([[v] for v in bits(total([[x] for x in xs]),t)])
from pathlib import Path
from hashlib import sha256
CODE_SHA='5b04e9f719783a50241269052eb889cc700db8e3b10c1be35d21313732c177b3'
def codes(src):
    b=Path(src).read_bytes()
    assert sha256(b).hexdigest()==CODE_SHA
    vv=list(map(int,b.split()))
    assert len(vv)==4322 and vv[:2]==[216,8]
    for i in range(216):
        start=2+20*i
        assert vv[start]==19
        s=vv[start+1:start+20]
        assert len(set(s))==19 and min(s)>=0 and max(s)<256
        assert min((a^b).bit_count() for a,b in combinations(s,2))>=3
        even=sum(1-P[x] for x in s)
        if even in (9,10):
            yield i,frozenset(x^(even==10) for x in s)

def Or(xs):
    v=F
    for x in xs:v=or_(v,x)
    return v
@lru_cache(None)
def signatures(opp,q,t):
    from itertools import combinations_with_replacement
    return {tuple(a.count(u) for u in opp)
            for a in combinations_with_replacement(opp,8-q) if accepts(a,t)}

def gen(path,holes,label,mode):
    global C,_CNF_VAR_COUNT
    C=[[T]];_CNF_VAR_COUNT=1
    c,l=moment(9,10)[label]
    (d,r),=moment(10,9)
    assert c==d==0
    prof=l,r
    types=[tuple(t for t,p in enumerate(pp) if p) for pp in prof]
    NB=[[x^(1<<j) for j in range(8)] for x in range(256)]
    Q=[sum(y in holes for y in nb) for nb in NB]
    assert max(Q)<=1 and all(Q[x]==0 for x in holes)
    V=[]
    for x in range(256):
        if x in holes: V.append({-1:T});continue
        allowed=[t for t in types[P[x]] if t%2==Q[x]]
        if len(allowed)==1:V.append({allowed[0]:T});continue
        if len(allowed)==2:
            v=fresh();V.append(dict(zip(allowed,(v,-v))));continue
        row={t:fresh() for t in allowed};V.append(row)
        C.append(list(row.values()))
        C.extend([[-a,-b] for a,b in combinations(row.values(),2)])
    for s in (0,1):
        for t,count in enumerate(prof[s]):
            if not count:continue
            buf=[V[x][t] for x in L[s] if t in V[x]]
            exact_small(buf,count)
    for x in range(256):
        s=P[x];opp=types[1-s]
        options=[]
        for y in NB[x]:
            if y not in holes:options.append(tuple(V[y].items()))
        for row in product(*options):
            counts=tuple(sum(t==f for t,v in row) for f in opp)
            bad=[-v for t,v in row if v!=T]
            for t,v in V[x].items():
                if counts not in signatures(opp,Q[x],t):C.append((-v,*bad) if v!=T else bad)
    if mode!='geom':
        B=[F if x in holes else fresh() for x in range(256)]
        C.append([-next(v for v in B if v!=F)])
        for x,nb in enumerate(NB):
            lhs=B[x] if Q[x] else F
            rhs=xor(T if Q[x] else F,Or(v for t,v in V[x].items() if t>=0 and t&2))
            for j,y in enumerate(nb):
                lhs=xor(lhs,B[y])
                if y not in holes and (x&((1<<j)-1)).bit_count()%2:rhs=-rhs
            C.extend([[-lhs,rhs],[lhs,-rhs]])
            lhs=F
            rhs=T if (sum(Q[y] for y in nb)//2)%2 else F
            for j,y in enumerate(nb):
                if Q[y]:lhs=xor(lhs,B[y])
                rhs=xor(rhs,Or(v for t,v in V[y].items() if t>=0 and t&2))
                if Q[y] and (x&((1<<j)-1)).bit_count()%2:rhs=-rhs
            C.extend([[-lhs,rhs],[lhs,-rhs]])
    if mode=='exact':
        edges={}
        for x,nb in enumerate(NB):
            for j,y in enumerate(nb):
                if x<y:
                    edges[x,y]=xor(B[x],B[y])*(-1 if ((x&((1<<j)-1)).bit_count()%2) else 1)
        for x,nb in enumerate(NB):
            ng=total([[edges[min(x,y),max(x,y)]] for y in nb if y not in holes])
            for t,v in V[x].items():
                D=(8-Q[x]-(0 if t==-1 else t))//2
                C.extend([[-v,z] for z in bits(ng,D)])
    assert all(0<abs(v)<=_CNF_VAR_COUNT for c in C for v in c)
    with Path(path).open('w') as f:
        print('p cnf',_CNF_VAR_COUNT,len(C),file=f)
        f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
    return _CNF_VAR_COUNT,len(C)

if __name__=='__main__':
    case=int(sys.argv[2])
    lab=int(sys.argv[3])
    mode=sys.argv[4] if len(sys.argv)>4 else 'mod4'
    path=sys.argv[1]
    data=sys.argv[5] if len(sys.argv)>5 else 'opt19.txt'
    assert lab in (1,4,6,7) and mode in ('geom','mod4','exact')
    print(gen(path,dict(codes(data))[case],lab,mode))
