"""Independent backward-suffix exact checker for three order-two slit tapes."""
from collections import Counter,defaultdict
from itertools import combinations, product
from math import gcd

def sparse(D):return tuple(sorted((p,c) for p,c in D.items() if c))
def signed(j,eps):
    if not eps:return (j,1)
    q,r=divmod(j,2)
    return (r,eps**(q%2))

def fx(equals,eps,off=0,negate=False):
    D=Counter()
    for (i,j),v in equals:
        k,h=signed(j+off,eps if i==1 else 0)
        D[i,k]+=v*h*(-1 if negate else 1)
    return sparse(D)

def check(w,eps=0):
    s=r=0; A=[]; J=0
    S=[(0,0,0,())]
    for c in map(int,w):
        step=1-2*s
        if c==1:A.append((r,step));J+=step
        if c==2:
            assert (s,r) in ((0,0),(1,1))
            r^=1
        s^=1
        z=0;F=Counter()
        for row,sgn in reversed(A):
            j=z-int(sgn<0)
            F[0,j]+=sgn
            if row:
                k,h=signed(j,eps)
                F[1,k]+=sgn*h
            z+=sgn
        assert z==J
        S.append((s,r,z,sparse(F)))
    assert S[-1]==S[0] and len(w) in (16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    pure=set();mix=defaultdict(set)
    for i,j in combinations(range(len(w)),2):
        p,q=S[i],S[j]
        if p[:2]!=q[:2]:continue
        if "2" not in w[i:j] and abs(p[2]-q[2]) in (1,2,4,8,16):continue
        if p[2]>q[2]:p,q=q,p
        D=Counter(dict(p[3]));D.subtract(dict(q[3]));R=sparse(D)
        if p[2]==q[2]:
            assert R and all(k[0]==1 for k,v in R)
            pure.add(fx(R,eps,0,R[0][1]<0))
        else:
            mix[q[2]-p[2]].add(fx(R,eps,-p[2]))
    return pure,mix

def can_lattice(M,x,p=None):
    # Whether x is in the 2-saturation of the integer span of M in Z².
    def det(a,b):return a[0]*b[1]-a[1]*b[0]
    def ind(M):
        z=0
        for a,b in combinations(M,2):z=gcd(z,det(a,b))
        return z
    def p2(k):return ((k%p)!=0 if p else k>0 and (k&(k-1))==0)
    v=ind(M)
    if v:return p2(v//ind(M+[x]))
    if not M:return x==(0,0)
    if ind(M+[x]):return False
    i=0 if M[0][0] else 1
    d=gcd(*(v[i] for v in M))
    return p2(d//gcd(d,x[i]))

def norm(a,d,eps):
    return fx(tuple(((0,i),v) for i,v in a)+tuple(((1,i),v) for i,v in d),eps)
a1=[(0,-1)]
a2=[(0,-1),(1,-1)]
a3=[(0,-1),(1,-1),(2,-1)]
P,R=check('2010101201210201',-1)
assert {tuple(v for k,v in p) for p in P}=={(1,)}
assert {g:len(q) for g,q in R.items()}=={1:3,2:1,3:1}
assert R[3]=={norm(a3,[(1,-1)],-1)}
P,R=check('2010120121010210',1)
assert P=={norm([],[(0,1)],1),norm([],[(1,1)],1)}
assert R=={1:{norm(a1,[],1),norm(a1,[(0,-1),(1,-1)],1)},
           2:{norm(a2,[(0,-1),(1,-1)],1),norm(a2,[(1,-1)],1)},
           3:{norm(a3,[(0,-1),(1,-1)],1)}}
P,R=check('20101012012101021020121021010201')
assert len(P)==10
for row in P:
    D={e:c for (i,e),c in row}
    assert len(D)==1 or (len(D)==2 and max(D)-min(D)==2)
    assert all(abs(v)==1 for v in D.values())
Q={g:Counter((sum(c for (i,j),c in rs if i==0),sum(c for (i,j),c in rs if i==1)) for rs in m)for g,m in R.items()}
assert Q=={1:Counter({(-1,-2):4,(-1,0):4,(-1,-1):3,(-1,1):1,(-1,-3):1}),
           2:Counter({(-2,-1):3,(-2,-2):2,(-2,0):1,(-2,-3):1}),
           3:Counter({(-3,-2):2,(-3,-1):1,(-3,-3):1})}
v=[(g,n,(z-k,k)) for g,m in Q.items() for (z,k),n in m.items()
   if not can_lattice([(z-k,k)],(1,0)) and not can_lattice([(z-k,k)],(0,1))]
assert len(v)==8
X=set()
for opts in product((False,True),repeat=len(v)):
    subset=[x for on,x in zip(opts,v) if on]; relations=[r for _,_,r in subset]
    if any(can_lattice(relations,q) for q in ((1,0),(0,1))):continue
    X.add(tuple(sum(k for h,k,r in subset if h==g)for g in (1,2,3)))
maximal={r for r in X if not any(r!=s and all(a<=b for a,b in zip(r,s))for s in X)}
assert maximal=={(0,0,4),(1,1,2),(5,3,1)}
print("PASS: exact anti/plus C16 profiles, generic C32 profiles, and all affine augmentation cases.")

def pspecific(p):
    X=set()
    for opts in product((False,True),repeat=len(v)):
        S=[w for e,w in zip(opts,v)if e];M=[q for j,n,q in S]
        if any(can_lattice(M,x,p) for x in ((1,0),(0,1))):continue
        X.add(tuple(sum(k for j,k,q in S if j==i)for i in (1,2,3)))
    return {x for x in X if not any(x!=y and all(a<=b for a,b in zip(x,y)) for y in X)}
assert max(abs(a[0]*b[1]-a[1]*b[0]) for (_,_,a),(_,_,b) in combinations(v,2))==8
assert pspecific(5)=={(1,1,2),(1,3,0),(4,0,1)}
assert pspecific(7)=={(0,1,1),(0,3,0),(1,0,2),(4,0,0)}
assert pspecific(11)=={(0,0,2),(0,3,0),(4,0,0)}
# p=5, |J|=5 and a=2b mod J. With N=T−I, Nb=w and
# Na=2w, Nd=−w, the linear correction at T=1+N is
# 2 f'_a(1)−f'_d(1). Here ambient constant columns are a,d.
roots=defaultdict(list)
for gap,rs in R.items():
    for row in rs:
        c=sum(v for (i,j),v in row if i==1)
        if (gap,c) in ((1,-2),(3,-1)):
            k=sum(j*v*(2 if i==0 else -1) for (i,j),v in row)
            roots[gap].append(k%5)
# The only compatible gap-3 row at the ratio is k=-1.
assert {j:sorted(w) for j,w in roots.items()}=={1:[0,2,3,4],3:[3]}
for k,word in enumerate(("01210201","10210102","10102012","01012102","01201012")):
    s=r=x=y=0;states=[(s,r,x,y)]
    for c in map(int,word):
        if c==2:
            assert (s,r) in ((0,0),(1,1));r^=1
        if c==1:
            a,z=(2,k) if r==0 else (1,0)
            if s==0:x,y=(x+a)%5,(y+x+z)%5
            else:x,y=(x-a)%5,(y-x+a-z)%5
        s^=1;states.append((s,r,x,y))
    assert states[0]==states[-1] and len(set(states[:-1]))==8
print("PASS: p-primary profiles, all normalized critical mod-five roots, and five exact residual C8s.")
