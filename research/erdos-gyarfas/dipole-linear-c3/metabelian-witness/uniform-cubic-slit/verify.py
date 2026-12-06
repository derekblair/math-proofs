from collections import Counter,defaultdict
from itertools import combinations,product
W='20101012012101021020121021010201'
def trace(w,W=False):
 q=0;s=r=0;P=Counter();S=[(s,r,q,P)]
 for c in map(int,w):
  if c==1:
   d=1-2*s;q+=d
   P=Counter({(i,j+d):v for (i,j),v in P.items()})
   P[r,0 if d==1 else -1]+=d
   P=Counter({k:v for k,v in P.items() if v})
  if c==2:
   assert(s,r) in ((0,0),(1,1));r^=1
  s^=1;S.append((s,r,q,P))
 return S
def mixed(w):
 S=trace(w); assert S[-1]==S[0]
 R=defaultdict(set);D=set()
 for i,j in combinations(range(len(w)),2):
  p,q=S[i],S[j]
  if p[:2]!=q[:2]:continue
  r=abs(q[2]-p[2])
  if '2' not in w[i:j] and r in (1,2,4,8,16):continue
  if p[2]>q[2]:p,q=q,p
  a=Counter(p[3]);a.subtract(q[3])
  R[r].add(tuple(sorted(((i,j-(p[2] if r else 0)),v) for (i,j),v in a.items() if v)))
 return R
R=mixed(W)
def aug(rs):return tuple(sum(v for (i,j),v in rs if i==p) for p in (0,1))
def X(rs,lam,p):return sum(v*pow(lam,j,p) for (i,j),v in rs if i==1)%p

from math import gcd
def pow2(n):return n>0 and n&(n-1)==0
def sat(rows,v):
    rank2=lambda rs:gcd(*(a*d-b*c for (a,b),(c,d) in combinations(rs,2)))
    g=rank2(rows);q=rank2([*rows,v])
    if g:return pow2(g//q)
    if q:return False
    if not rows:return v==(0,0)
    i=next(i for i in range(2) if rows[0][i]);g=gcd(*(x[i] for x in rows))
    return pow2(g//gcd(g,v[i]))
def classes(rows,nonzero):
    R=sorted(set(map(aug,rows)))
    for flags in product([False,True],repeat=len(R)):
        selected=[a for a,on in zip(R,flags) if on]
        if not any(sat(selected,e) for e in nonzero):yield set(selected)
def cyc(z):
    out=Counter()
    for (i,k),v in z:
        k%=3
        if k==2:
            out[i,0]-=v;out[i,1]-=v
        else:out[i,k]+=v
    return tuple(sorted((q,v) for q,v in out.items() if v))
def coeff(i,k,v=1):return (((i,k),v),)
def delta(k,v=1):return (((0,k),-v),((1,k),v))
assert len(R[0])>=10
for row in R[0]:
    D=dict(row)
    I={j for i,j in D}
    assert all(D.get((0,j),0)==-D.get((1,j),0) and abs(D.get((1,j),0))==1 for j in I)
    assert len(I)==1 or (len(I)==2 and max(I)-min(I)==2)
Z3b=tuple(((1,i),-1) for i in range(3))
assert Z3b in R[3]
assert {cyc(w) for w in R[3]-{Z3b}}=={cyc(delta(1,-1)),cyc(delta(0)),cyc(delta(2))}
rows=R[1]|R[2]
assert max(sum(aug(r) in C for j in [1,2] for r in R[j]) for C in classes(rows,[(1,0),(0,1)]))==8

W0='01012012012012102012102102102012'
T=trace(W0)
assert T[-1][:3]==(0,0,3) and not cyc(T[-1][3].items())
P=set();M=set()
for x,y in combinations(T[:-1],2):
    if x[:2]!=y[:2]:continue
    q=(y[2]-x[2])%3
    d=Counter(x[3]);d.subtract(y[3])
    line=cyc((((i,j-x[2]+(q==2)),v*(-1 if q==2 else 1)) for (i,j),v in d.items()))
    if q:P0=M
    else:P0=P
    P0.add(line)
allowed={cyc(delta(i,s)) for i in range(3) for s in (-2,-1,1,2)}
allowed|={cyc(tuple(sorted((*delta(i,s),*delta(i+1,-s))))) for i in range(3) for s in (-1,1)}
assert P<=allowed and len(P)==8 and len(M)==14
def added(vals,b):return [(aug(t)[0]+b*aug(t)[1])%3 for t in vals]
assert [sum((aug(t)[0]%3==0 and aug(t)[1]%3==0) for t in M),
        added(M,1).count(0),added(M,2).count(0)]==[0,0,4]

# Small J = C3: exact rhs row groups after applying N.
D={}
for i,j in [(0,1),(1,0),(1,2)]:
    C=defaultdict(set)
    for r in [1,2]:
        for row in R[r]:
            a,b=aug(row)
            if ((a and not b) or (b and not a)) or (a*i+b*j)%3:continue
            C[a,b].add((r,sum(k*v*(i if c==0 else j) for (c,k),v in row)%3))
    D[i,j]=dict(C)
assert D=={(0,1):{(2,-3):{(1,0)},(1,-3):{(2,0)}},(1,0):{},
  (1,2):{(-2,1):{(1,0)},(1,-2):{(1,0),(1,1),(1,2)},(-1,-1):{(2,0),(2,1),(2,2)}}}
def run(w,state,step):
    states=[]
    for c in map(int,w):
        assert c!=2 or state[0]==state[1]
        states.append(state);state=step(state,c)
    return state,states
def proj(u,v,m):
    def step(s,c):
        p,r,x=s
        if c==1:x+=(1-2*p)*(u if r==0 else v)
        return 1-p,r^(c==2),x%m
    return step
for w,u,v,m in [('01201012',2,1,10**6+1),('01012012',1,-1,3)]:
    z,seen=run(w,(0,0,0),proj(u,v,m))
    assert z==(0,0,0) and len(set(seen))==8
    t=trace(w)
    assert abs(t[-1][2])==1
H=['0101012102102102','0121010102012012','0101210210210201']
for h,k in product(range(3),repeat=2):
    def step(s,c):
        p,r,u,v=s
        if c==1:
            if p:u-=1-2*r;v-=k+u+(h if r else 0)
            else:v+=k+u+(h if r else 0);u+=1-2*r
        return 1-p,r^(c==2),u,v%3
    w=H[(k-h)%3]
    root=(0,0,0,0)
    z,seen=run(w,root,step)
    assert z==root and len(set(seen))==16
    D=defaultdict(list)
    for p,r,u,v in seen:D[p,r].append(u)
    assert max(max(L)-min(L) for L in D.values())<=3
print("PASS small unipotent image: exact row groups, 2 projected C8 and 9 infinite-offset C16 checks")

for lam in [2,4]:
    G=defaultdict(set)
    for r in [1,2]:
        for z in R[r]:
            G[aug(z)].add(X(z,lam,7)*pow(pow(lam,r,7)-1,-1,7)%7)
    normed=[set().union(*(G[c]for c in C)) for C in classes(rows,[(1,0),(0,1),(0,3)])]
    assert max(map(len,normed))==4
DD={2:["01012012012012102012102102102012","01012010120101201201012102012102","01012010120101201012102012102102"],
    4:["01012012012012012012012012012102","01012010120101201012012102102012","01012010120101201201012102102102"]}
for lam in (2,4):
    for kind,w in enumerate(DD[lam]):
        d=(0,1) if kind==0 else (kind,0)
        def step(p,c):
            s,r,z,x,y=p
            if c==1:
                a,b= d if r else (1,0)
                if s:z=(z-r)*pow(lam,-1,7);x-=a;y-=b
                else:z=z*lam+r;x+=a;y+=b
            return 1-s,r^(c==2),z%7,x%3,y%3
        root=(0,0,0,0,0)
        z,U=run(w,root,step)
        assert z==root and len(set(U))==32
print("PASS cyclotomic image seven: at most four mixed roots with nonzero norm, six literal norm-zero C32 lifts")
print("PASS generic and norm-zero forward symbolic profiles")

