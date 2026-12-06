"""Necessary sign-independent CNF for the (13,14) profile at 1371."""
from pathlib import Path
from itertools import combinations, product
from patterns13_14 import PATS
import sys
P=[x.bit_count()%2 for x in range(256)]
L=[[x for x in range(256) if P[x]==s] for s in range(2)]
C=[]; n=0
def fresh():
    global n
    n+=1;return n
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
alpha=int(sys.argv[2])
assert alpha in (1,4)
pattern=int(sys.argv[3]) if len(sys.argv)>3 else -1
exact='--exact' in sys.argv
def anchoring():
    if alpha==1:
        return tuple(zip((1,2,4,8,16,32,64,128),('4+','4+','H','2-','2-','2-','3+','3+')))
    if pattern<0:return ()
    b=[]
    for n,c in zip(PATS[pattern],('H','2+','2-','3+','3-','4+','4-')):b.extend([c]*n)
    return tuple(zip((1,2,4,8,16,32,64,128),b))
anchors=anchoring()
caps={x:1 if c.endswith('+') else -1 for x,c in anchors if c!='H'}
if alpha==1:caps[3]=0
square={}
for (x,tx),(y,ty) in combinations(anchors,2):
    if tx=='H' or ty=='H':continue
    q0=1 if tx.endswith('+') else -1
    q1=1 if ty.endswith('+') else -1
    square[x^y]=tuple(((int(tx[0]),e),(int(ty[0]),-e*q0*q1)) for e in (-1,1))
H=[fresh() for _ in P]
A=[fresh() for x in range(256)]
NB=[[x^(1<<i) for i in range(8)] for x in range(256)]
Q=[total([[H[y]] for y in nb]) for nb in NB]
F2=[and_(-H[x],and_(-Q[x][0],-A[x])) for x in range(256)]

def signed_ok(n2,n3,nA,t,rhs,g,force=None,options=((),)):
    for c in range(-nA,nA+1,2):
        if force is not None and c!=force:continue
        b=rhs-2*t-(g-2)*c
        a=t-b-c
        if abs(a)<=n2 and abs(b)<=n3 and (n2-a)%2==0 and (n3-b)%2==0:
            counts={j:((n+v)//2,(n-v)//2) for j,n,v in ((2,n2,a),(3,n3,b),(g,nA,c))}
            if any(all(sum((i,e)==(j,d) for i,e in option) <= counts[j][d==-1]
                       for j in counts for d in (-1,1)) for option in options):
                return True
    return False

for x in range(256):
    s=P[x]; nb=NB[x]
    anomaly=4 if s else alpha
    opp=alpha if s else 4
    C.append([-H[x],-A[x]])
    C.append([Q[x][0] if anomaly%2 else -Q[x][0],-A[x]])
    C.extend([[-H[x],-H[y]] for y in nb if x<y])
    v2=total([[F2[y]] for y in nb])
    vA=total([[A[y]] for y in nb])
    for q,n2,nA in product(range(9),repeat=3):
        n3=8-q-n2-nA
        if n3<0:continue
        bad=[-z for z in bits(Q[x],q)+bits(v2,n2)+bits(vA,nA)]
        cap=caps.get(x)
        if not signed_ok(n2,n3,nA,0,0,opp,cap,square.get(x,((),))): C.append([-H[x]]+bad)
        if not signed_ok(n2,n3,nA,2+(q%2),8,opp,cap,square.get(x,((),))): C.append([H[x],A[x]]+bad)
        if not signed_ok(n2,n3,nA,anomaly,8,opp,cap,square.get(x,((),))): C.append([-A[x]]+bad)
for s,number,pressure,nanom in [(0,13,10 if alpha==1 else 12,1),(1,14,8,2)]:
    exact_small([H[x] for x in L[s]],number)
    qcount=total([Q[x][1:] for x in L[s]])
    C.extend([[v] for v in bits(qcount,pressure)])
    exact_small([A[x] for x in L[s]],nanom)
C.append([A[0]])
for x,c in anchors:
    if c=='H':
        C.append([H[x]])
        continue
    C.append([-H[x]])
    C.append([A[x] if c[0]=='4' else -A[x]])
    C.append([Q[x][0] if c[0]=='3' else -Q[x][0]])
if exact:
    B=[fresh() for _ in P]
    C.append([-B[0]])
    for x,c in anchors:
        if c!='H': C.append([-B[x] if c.endswith('+') else B[x]])
    signed={}
    for x,nb in enumerate(NB):
        C.append([-H[x],-B[x]]) # gauge at a hole is irrelevant.
        for j,y in enumerate(nb):
            if x<y:
                signed[x,y]=xor(B[x],B[y])*(-1 if ((x&((1<<j)-1)).bit_count()%2) else 1)
    for x,nb in enumerate(NB):
        tc=4 if P[x] else alpha
        bad=total([[and_(-H[y],signed[min(x,y),max(x,y)])] for y in nb])
        C.extend([[-H[x],b] for b in bits(bad,4)])
        for q in range(9):
            qneg=[-z for z in bits(Q[x],q)]
            for is_anomaly in (0,1):
                f=tc if is_anomaly else 2+q%2
                cond=[H[x],-A[x] if is_anomaly else A[x],*qneg]
                d=8-q-f
                if d%2 or d<0:C.append(cond)
                else:C.extend([cond+[v] for v in bits(bad,d//2)])
if '--weighted' in sys.argv:
    assert exact
    w=[]
    for y in range(256):
        f3=and_(-H[y],and_(Q[y][0],-A[y]))
        is_four=(P[y]==1 or alpha==4)
        w.append([or_(f3,F if is_four else A[y]), or_(F2[y],f3), A[y] if is_four else F])
    for x,nb in enumerate(NB):
        plus=total([[and_(-signed[min(x,y),max(x,y)],b) for b in w[y]] for y in nb])
        minus=total([[and_(signed[min(x,y),max(x,y)],b) for b in w[y]] for y in nb])
        corresponding=add(minus,[F,F,F,-H[x]])
        for i in range(max(len(plus),len(corresponding))):
            pbit=plus[i] if i<len(plus) else F
            mbit=corresponding[i] if i<len(corresponding) else F
            C.extend([[-pbit,mbit],[pbit,-mbit]])
internals=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--internal=')]
if internals:
    assert alpha==4 and pattern==13 and '--lex' not in sys.argv
    m,=internals
    assert 0<=m<=4
    for i,x in enumerate((7,11,13,14)):
        C.append([H[x] if i<m else -H[x]])
    if m==2 and '--q-at-3=4' in sys.argv:
        # Only in the subcase q(3)=4 is site 3 a retained normal
        # field 2 needing an exterior field-4 neighbor. S4 on axes 4
        # through 7 puts some such neighbor at 19.
        C.extend([[v] for v in bits(Q[3],4)])
        C.append([A[19]])
    if m==2 and '--q-at-3=exterior-hole' in sys.argv:
        # If q(3)>4 at least one exterior neighbor is a hole; the
        # same S4 puts one at 19. No further degree is assumed.
        C.append([H[19]])
if '--lex' in sys.argv:
    for (a,ta),(b,tb) in combinations(anchors,2):
        if ta!=tb:continue
        eq=T
        for vars in (H,A):
            for x in range(256):
                y=x^(a|b) if bool(x&a)!=bool(x&b) else x
                if x>=y:continue
                C.append([-eq,-vars[x],vars[y]])
                eq=and_(eq,-xor(vars[x],vars[y]))
if '--direct-count' in sys.argv:
    for s,o in ((0,92 if alpha==1 else 88),(1,88)):
        C.extend([[v] for v in bits(total([[Q[x][0]] for x in L[s]]),o)])
if '--mod4' in sys.argv:
    Spin=[fresh() for _ in P]
    C.append([-Spin[0]])
    for x,c in anchors:
        if c!='H':C.append([-Spin[x] if c.endswith('+') else Spin[x]])
    for x in range(256):
        C.append([-H[x],-Spin[x]])
        T1=and_(-H[x],-A[x]) # normal fields 2/3 have bit 1; exceptional fields 1/4 and holes do not.
        rhs=xor(xor(Q[x][0],Q[x][1]),T1)
        lhs=and_(Q[x][0],Spin[x])
        for j,y in enumerate(NB[x]):
            lhs=xor(lhs,Spin[y])
            if (x&((1<<j)-1)).bit_count()%2:
                rhs=xor(rhs,-H[y])
        C.extend([[-lhs,rhs],[lhs,-rhs]])
    if '--direct-count' in sys.argv:
        for x in range(256):
            lhs=F
            rhs=total([[Q[y][0]] for y in NB[x]])[1]
            for j,y in enumerate(NB[x]):
                lhs=xor(lhs,and_(Q[y][0],Spin[y]))
                rhs=xor(rhs,and_(-H[y],-A[y]))
                if (x&((1<<j)-1)).bit_count()%2:
                    rhs=xor(rhs,Q[y][0])
            C.extend([[-lhs,rhs],[lhs,-rhs]])
with Path(sys.argv[1]).open('w') as f:
    print('p cnf',n,len(C),file=f)
    f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
print(n,len(C))
