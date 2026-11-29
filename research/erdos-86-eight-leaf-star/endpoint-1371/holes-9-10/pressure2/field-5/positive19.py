"""Necessary CNF for 9/10 independent hole normal form at 1371."""
from pathlib import Path
from itertools import combinations, combinations_with_replacement, product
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
@lru_cache(None)
def comps(n,d):
    if d==1:return [(n,)]
    return [(v,*t) for v in range(n+1) for t in comps(n-v,d-1)]

def Or(xs):
    v=F
    for x in xs:v=or_(v,x)
    return v

label,case=int(sys.argv[2]),sys.argv[3]
c,plo=moment(9,10)[label]; (d,phi),=moment(10,9)
assert label in (2,3,5) and d==0
if c==2:
    assert case=='pair'
    anch=(1,2)
else:
    assert label==3
    if case=='shared':anch=(1,2,13)
    elif case=='triangle':anch=(1,2,4)
    elif case=='tetra':anch=(1,2,4,7)
    else:
        assert case.startswith('disjoint')
        import pairs
        a,b=list(pairs.orbits.values())[int(case[8:])]
        anch=(1,2,a^1,b^1)
prof=plo,phi
types=[tuple(t for t,p in enumerate(pp) if p) for pp in prof]
H=[fresh() for _ in P]
V=[{t:fresh() for t in types[P[x]]} for x in range(256)]
NB=[[x^1<<j for j in range(8)] for x in range(256)]
Q=[total([[H[y]] for y in nb]) for nb in NB]
C.extend([[H[x]] for x in anch])
t_anom=5 if label==2 else 1
star5=[int(a.split('=')[1]) for a in sys.argv if a.startswith('--star5=')]
if star5:
    assert label==2 and '--anomaly-anchor' in sys.argv
    m,=star5
    assert m in (4,13)
    for y in NB[5]:
        if y!=1:C.append([V[y][4 if y==m else 2]])
if c==2 and '--anomaly-anchor' in sys.argv:
    C.append([V[5][t_anom]])
    forced=[x.split('=')[1] for x in sys.argv if x.startswith('--pair-fields=')]
    if forced:
        a,b=map(int,forced[0].split(','))
        assert (a,b) in ((2,2),(2,4),(4,4))
        C.extend([[V[0][a]],[V[3][b]]])
for x in range(256):
    one=[H[x],*V[x].values()]
    C.append(one)
    C.extend([[-a,-b] for a,b in combinations(one,2)])
    for t,v in V[x].items():C.append([-v,Q[x][0] if t%2 else -Q[x][0]])
    if P[x]==1:
        C.extend([[-v] for v in Q[x][1:]])
    else:
        q=sum(y in anch for y in NB[x])
        if q>1:C.extend([[v] for v in bits(Q[x],q)])
        elif c==2 or case in ('shared',) or case.startswith('disjoint'): C.extend([[-v] for v in Q[x][1:]])
    for y in range(x+1,256):
        dist=(x^y).bit_count()
        if dist==1 or (dist==2 and not (x in anch and y in anch)):
            C.append([-H[x],-H[y]])
for s in (0,1):
    exact_small([H[x] for x in L[s]],9+s)
    for t,n in enumerate(prof[s]):
        if n:exact_small([V[x][t] for x in L[s]],n)
signatures={}
ql=[]
for s in (0,1):
    opp=types[1-s]
    for q in range(4 if not s else 2):
        for t in (-1,*types[s]):
            if t==-1 and q or t!=-1 and (t%2!=q%2):continue
            valset=set()
            for a in combinations_with_replacement(opp,8-q):
                if accepts(a,t):valset.add(tuple(a.count(v) for v in opp))
            signatures[s,q,t]=valset
for x,nb in enumerate(NB):
    s=P[x];opp=types[1-s]
    counter=[total([[V[y][t]] for y in nb]) for t in opp[:-1]]
    for (ss,q,t),allowed in signatures.items():
        if s!=ss:continue
        chosen=H[x] if t==-1 else V[x][t]
        for row in comps(8-q,len(opp)):
            if row in allowed:continue
            C.append([-chosen,*[-z for z in bits(Q[x],q)],*[-z for xx,val in zip(counter,row) for z in bits(xx,val)]])
if '--lex' in sys.argv:
    fixed=set(anch)
    for a,b in combinations((1<<i for i in range(8)),2):
        if {x^(a|b) if bool(x&a)!=bool(x&b) else x for x in fixed}!=fixed:continue
        if c==2 and '--anomaly-anchor' in sys.argv and bool(5&a)!=bool(5&b):continue
        if star5 and bool(m&a)!=bool(m&b):continue
        eq=T
        coordinates=[H]+[[V[x].get(t,F) for x in range(256)] for t in range(6)]
        for vv in coordinates:
            for x in range(256):
                y=x^(a|b) if bool(x&a)!=bool(x&b) else x
                if x>=y:continue
                C.append([-eq,-vv[x],vv[y]])
                eq=and_(eq,-xor(vv[x],vv[y]))
if '--mod4' in sys.argv:
    B=[fresh() for _ in P]
    C.extend([[-H[x],-B[x]] for x in range(256)])
    if c==2 and '--anomaly-anchor' in sys.argv:
        C.append([-B[0]])
        r=xor(V[0][4],V[3][4])
        C.extend([[r,B[3]],[-r,-B[3]]])
        g=V[0][4] if t_anom==5 else -V[0][4]
        C.extend([[g,B[5]],[-g,-B[5]]])
        if star5:
            for j,y in enumerate(NB[5]):
                if y==1:continue
                neg=(y==m)^bool((5&((1<<j)-1)).bit_count()%2)
                C.extend([[-B[5],-B[y]],[B[5],B[y]]] if neg else [[-B[5],B[y]],[B[5],-B[y]]])
    for x,nb in enumerate(NB):
        lhs=and_(Q[x][0],B[x])
        rhs=xor(xor(Q[x][0],Q[x][1]),Or(v for t,v in V[x].items() if t&2))
        for j,y in enumerate(nb):
            lhs=xor(lhs,B[y])
            if (x&((1<<j)-1)).bit_count()%2:rhs=xor(rhs,-H[y])
        C.extend([[-lhs,rhs],[lhs,-rhs]])
        lhs=F
        rhs=total([[Q[y][0]] for y in nb])[1]
        for j,y in enumerate(nb):
            lhs=xor(lhs,and_(Q[y][0],B[y]))
            rhs=xor(rhs,Or(v for t,v in V[y].items() if t&2))
            if (x&((1<<j)-1)).bit_count()%2:rhs=xor(rhs,Q[y][0])
        C.extend([[-lhs,rhs],[lhs,-rhs]])
if '--exact' in sys.argv:
    assert '--mod4' in sys.argv
    edge={}
    for x,nb in enumerate(NB):
        for j,y in enumerate(nb):
            if x<y:edge[x,y]=xor(B[x],B[y])*(-1 if ((x&((1<<j)-1)).bit_count()%2) else 1)
    for x,nb in enumerate(NB):
        ng=total([[and_(-H[y],edge[min(x,y),max(x,y)])] for y in nb])
        C.extend([[-H[x],z] for z in bits(ng,4)])
        for q in range(4 if P[x]==0 else 2):
            if q>1 and q!=sum(y in anch for y in nb):continue
            for t,v in V[x].items():
                if q%2!=t%2:continue
                d=8-q-t
                if d<0:
                    C.append([-v,*[-z for z in bits(Q[x],q)]])
                    continue
                C.extend([[-v,*[-z for z in bits(Q[x],q)],a] for a in bits(ng,d//2)])
assert all(0<abs(v)<=_CNF_VAR_COUNT for c in C for v in c)
with Path(sys.argv[1]).open('w') as f:
    print('p cnf',_CNF_VAR_COUNT,len(C),file=f)
    f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
print(_CNF_VAR_COUNT,len(C))

maps=[a.split('=',1)[1] for a in sys.argv if a.startswith('--map=')]
if maps:
    import json
    open(maps[0],'w').write(json.dumps({'H':H,'V':V,'B':B if '--mod4' in sys.argv else None}))
