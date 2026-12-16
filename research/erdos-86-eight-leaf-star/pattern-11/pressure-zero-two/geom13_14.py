"""Necessary sign-independent CNF for the (13,14) profile at 1371."""
from pathlib import Path
from itertools import combinations, product
from patterns13_14 import PATS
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
ex=[a.split('=',1)[1] for a in sys.argv if a.startswith('--touch=')]
if ex:
    assert internals and m in (0,1)
    tag,=ex
    # Pair midpoints in the initial four coordinate directions.
    pairs=tuple(x for x in range(16) if x.bit_count()==2)
    if tag=='global-none':
        for x in pairs:
            for j in range(4,8):C.append([-H[x^(1<<j)]])
    elif tag=='m0-first':
        assert m==0
        C.append([H[19]])  # touch pair 3, exterior direction 16
    elif tag in ('m1-triple-none','m1-else-first'):
        assert m==1
        for x in (3,5,6):
            for j in range(4,8):C.append([-H[x^(1<<j)]])
        if tag=='m1-else-first':C.append([H[25]])
    elif tag=='m1-triple-in' or tag=='m1-triple-out':
        assert m==1
        C.extend([[H[19]],*[[v] for v in bits(Q[3],4)]])
        C.append([A[11] if tag.endswith('-in') else A[35]])
    else:raise ValueError(tag)
bcases=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--bridges=')]
if bcases:
    from bridges import B, orbit_representatives, pressure
    assert internals and m in (0,1) and not ex
    i,=bcases
    W,_=orbit_representatives(m)[i]
    C.extend([[H[x] if x in W else -H[x]] for x in B])
    # Every valid extension has total pressure 12. Pressure cannot
    # decrease under enlarging its hole set. Use single and pair cuts
    # before SAT so the tight cases propagate without binary addition.
    base=set((1,2,4,8,*[7][:m],*W))
    forbidden=(set(B)-base)|({7,11,13,14}-base)|{16,32,64,128}
    ccases=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--contacts=')]
    if ccases:
        from bridges import contact_reps
        k,=ccases
        group,Zs=contact_reps(m,i)
        Z,_=Zs[k]
        C.extend([[H[x] if x in Z else -H[x]] for x in group])
        base|=set(Z)
        forbidden|=set(group)-base
    con=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--one-contact=')]
    if con:
        from bridges import contact_reps
        assert i==0 and not ccases
        x,=con
        assert ((x,),10) in contact_reps(m,0)[1]
        C.append([H[x]])
        base.add(x)
    rem=[]
    for x in L[1]:
        if x in base or x in forbidden:continue
        if pressure(base|{x})>12:C.append([-H[x]])
        else:rem.append(x)
    for x,y in combinations(rem,2):
        if pressure(base|{x,y})>12:C.append([-H[x],-H[y]])
if '--isolated-extensions' in sys.argv:
    from independent_extensions import census
    assert bcases and i==0 and ccases==[0]
    sets,*_=census(m)
    opts=[]
    for Z in sets:
        r=fresh();opts.append(r)
        C.extend([[-r,H[x] if x in Z else -H[x]] for x in L[1]])
    C.append(opts)
if '--extensions' in sys.argv:
    from bridges import extensions
    assert bcases
    sets,_=extensions(m,i)
    choice=[]
    for Z in sets:
        r=fresh();choice.append(r)
        C.extend([[-r,H[x] if x in Z else -H[x]] for x in L[1]])
    C.append(choice)
origin=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--near-origin=')]
if origin:
    from near_origin import cases
    from bridges import pressure, N
    assert alpha==4 and pattern in (10,11)
    available,rows=cases(pattern)
    oi,=origin
    chosen,qpressure=rows[oi]
    base=set(chosen)
    C.extend([[H[x] if x in base else -H[x]] for x in available])
    contact = [a.split('=',1)[1] for a in sys.argv if a.startswith('--origin-contact=')]
    forbid=set()
    if contact:
        item,=contact
        if item=='none':
            forbid={x for x in L[0] if x.bit_count()>=4 and pressure(base|{x})>qpressure}
            C.extend([[-H[x]] for x in sorted(forbid)])
        else:
            x=int(item)
            assert x in L[0] and x.bit_count()>=4 and qpressure<pressure(base|{x})<=8
            C.append([H[x]])
            base.add(x)
    remaining=[]
    for x in L[0]:
        if x==0 or x.bit_count()==2 or x in (forbid|base):continue
        if pressure(base|{x})>8:C.append([-H[x]])
        else:remaining.append(x)
    for x,y in combinations(remaining,2):
        if pressure(base|{x,y})>8:C.append([-H[x],-H[y]])
excomp=[int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--origin-component-extensions=')]
if excomp:
    from component import extensions
    from bdd_sets import build
    assert origin and oi in (0,1)
    want,=excomp
    length=next((int(a.split('=',1)[1]) for a in sys.argv if a.startswith('--component-size=')),None)
    sig=next((tuple(map(int,a.split('=',1)[1].split(','))) for a in sys.argv if a.startswith('--component-sig=')),None)
    rootdeg=next((tuple(map(int,a.split('=',1)[1].split(','))) for a in sys.argv if a.startswith('--root-degree=')),None)
    rows,oriented,good=extensions(oi,want,length,sig,rootdeg)
    r,diagram=build(rows,L[0]);enc=[F,T]
    print('extension census',len(rows),oriented,good,len(diagram),flush=True)
    for i,a,b in diagram:
        v=fresh();h=H[L[0][i]]
        C.extend([[h,-v,enc[a]],[h,v,-enc[a]],[-h,-v,enc[b]],[-h,v,-enc[b]]])
        enc.append(v)
    C.append([enc[r]])
tailrows=[a.split('=',1)[1] for a in sys.argv if a.startswith('--finite-tail-rows=')]
if tailrows:
    from bdd_sets import build
    from bridges import pressure
    assert origin and oi in (0,1)
    file,=tailrows
    supplied=[tuple(map(int,x.split())) for x in Path(file).read_text().splitlines()]
    root_set=set(chosen)
    assert supplied and len(supplied)==len(set(supplied))
    assert all(len(x)==13 and len(set(x))==13 and root_set.issubset(x) and all(y in L[0] for y in x)
               and root_set=={y for y in x if y.bit_count()==2} and pressure(x)==8 for x in supplied)
    r,diagram=build(supplied,L[0]);enc=[F,T]
    print('finite group census',len(supplied),len(diagram),flush=True)
    for i,a,b in diagram:
        v=fresh();h=H[L[0][i]]
        C.extend([[h,-v,enc[a]],[h,v,-enc[a]],[-h,-v,enc[b]],[-h,v,-enc[b]]])
        enc.append(v)
    C.append([enc[r]])
if '--origin-ext' in sys.argv:
    from near_origin import extensions, extensions_six, ext_small_gap, quotient
    assert origin
    pp=rows[oi][1]
    extra=extensions(pattern,oi) if pp==8 else quotient(pattern,oi,extensions_six(pattern,oi) if pp==6 else ext_small_gap(pattern,oi))
    if '--bdd' in sys.argv:
        from bdd_sets import build
        opts=L[0]
        root,nodes=build(extra,opts)
        enc=[F,T]
        for i,a,b in nodes:
            v=fresh()
            h=H[opts[i]]
            C.extend([[h,-v,enc[a]],[h,v,-enc[a]],[-h,-v,enc[b]],[-h,v,-enc[b]]])
            enc.append(v)
        C.append([enc[root]])
        print('finite support BDD',len(extra),'support reps and',len(nodes),'nodes')
    else:
        choices=[]
        for W in extra:
            r=fresh();choices.append(r)
            C.extend([[-r,H[x] if x in W else -H[x]] for x in L[0]])
        C.append(choices)
if '--lex' in sys.argv:
    for (a,ta),(b,tb) in combinations(anchors,2):
        if ta!=tb:continue
        if origin:
            im=lambda x:x^(a|b) if bool(x&a)!=bool(x&b) else x
            if {im(x) for x in chosen}!=set(chosen):continue
        eq=T
        for vars in (A,H):
            for x in range(256):
                y=x^(a|b) if bool(x&a)!=bool(x&b) else x
                if x>=y:continue
                C.append([-eq,-vars[x],vars[y]])
                eq=and_(eq,-xor(vars[x],vars[y]))
if '--direct-count' in sys.argv:
    for s,o in ((0,92 if alpha==1 else 88),(1,88)):
        C.extend([[v] for v in bits(total([[Q[x][0]] for x in L[s]]),o)])
if any(x in sys.argv for x in ('--mod4','--mod8','--mod3')):
    Spin=[fresh() for _ in P]
    C.append([-Spin[0]])
    for x,c in anchors:
        if c!='H':C.append([-Spin[x] if c.endswith('+') else Spin[x]])
    for x in range(256):
        C.append([-H[x],-Spin[x]])
        if '--mod4' not in sys.argv and '--mod8' not in sys.argv:continue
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
if '--mod8' in sys.argv:
    # t=8-q-2n. Need only the low two bits of n for the mod-eight
    # congruence; at the three exceptional sites use the exact field.
    neg={}
    for x,nb in enumerate(NB):
        for j,y in enumerate(nb):
            if x<y:
                neg[x,y]=xor(Spin[x],Spin[y])*(-1 if (x&((1<<j)-1)).bit_count()%2 else 1)
    for x,nb in enumerate(NB):
        ng=total([[and_(-H[y],neg[min(x,y),max(x,y)])] for y in nb])
        C.extend([[-H[x],b] for b in bits(ng,4)])
        for q in range(9):
            partial=[-v for v in bits(Q[x],q)]
            for an in (False,True):
                t=(4 if P[x] else alpha) if an else 2+q%2
                cond=[H[x],-A[x] if an else A[x],*partial]
                d=8-q-t
                if d%2 or d<0:C.append(cond)
                else:
                    C.extend([cond+[v] for v in (bits(ng,d//2) if an else bits(ng[:2],d//2%4))])
if '--mod3' in sys.argv:
    def plus3(l,r):
        a,b=l;c,d=r
        z=and_(-a,-b);w=and_(-c,-d)
        return (or_(or_(and_(a,w),and_(z,c)),and_(b,d)),
                or_(or_(and_(b,w),and_(z,d)),and_(a,c)))
    def sum3(rr):
        while len(rr)>1:
            rr=[plus3(rr[i],rr[i+1]) if i+1<len(rr) else rr[i]
                for i in range(0,len(rr),2)]
        return rr[0]
    one=[and_(-h,-b) for h,b in zip(H,Spin)]
    two=[and_(-h,b) for h,b in zip(H,Spin)]
    for x, nb in enumerate(NB):
        X1,X2=sum3([(two[y],one[y]) if (x&((1<<j)-1)).bit_count()%2 else
                    (one[y],two[y]) for j,y in enumerate(nb)])
        normal2=and_(-A[x],-Q[x][0])
        R1=or_(and_(A[x],one[x]),and_(normal2,two[x]))
        R2=or_(and_(A[x],two[x]),and_(normal2,one[x]))
        C.extend([[-X1,R1],[X1,-R1],[-X2,R2],[X2,-R2]])
assert all(0<abs(v)<=_CNF_VAR_COUNT for c in C for v in c)
with Path(sys.argv[1]).open('w') as f:
    print('p cnf',_CNF_VAR_COUNT,len(C),file=f)
    f.writelines(' '.join(map(str,c))+' 0\n' for c in C)
print(_CNF_VAR_COUNT,len(C))
