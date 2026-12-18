from functools import lru_cache
from itertools import permutations
import pathlib,sys,json,math
from collections import defaultdict
actualsrc=pathlib.Path(sys.argv[1])
prior6_source=actualsrc/'Peter-Sumner-D17-N26-FlexibleMedian'
prior5_source=prior6_source/'Peter-Sumner-D17-N26-ExteriorInsertion'
prior4_source=prior5_source/'Peter-Sumner-D17-N26-HeavyPortal'
root=prior4_source/'Peter-Sumner-D17-N26-HiddenPortal'
previous=root/'Peter-Sumner-D17-N26-HeadPair'
# Copy the exact head-pair enumeration formulas below; verify their parent source in the manifest.
def old_cap(b,l):
    if b<=2:return b
    if l==2:return b+(b in (3,5,7))
    if l==3 and b>=5:return b+1
    return min(2*b-2,(3*(b+l))//2-2)
def cap(b,l,c,profile):
    u={1:1,11:21}.get(b,2*b-2)
    return min(u,old_cap(b,l+(c==1))) if profile else u

# Independent multiset recurrence: state (mass, attached leaves, children capped
# at 2). Factor for a bucket with w signed rooted types and t repetitions is
# C(w+t-1,t). For the optional cut, buckets are sorted by decreasing surplus and
# the last copy of each bucket must meet its prefix deadline.
def forests(groups,m,limit=None):
    D={(0,0,0):1}
    for b,l,s,w in sorted(groups,key=lambda g:-g[2]):
        P=D.copy()
        for (mass,leaves,c),cnt in D.items():
            for t in range(1,(m-mass)//b+1):
                used=mass+t*b
                if limit is not None and used+s>limit: break
                key=used,leaves+t*l,min(2,c+t)
                P[key]=P.get(key,0)+cnt*math.comb(w+t-1,t)
        D=P
    return {(l,c):w for (mass,l,c),w in D.items() if mass==m}
counts={1:{(1,0):1}}
for b in range(2,16):
    counts[b]=forests([(j,l,0,2*w) for j in range(1,b)
                       for (l,c),w in counts[j].items()],b-1)

# Independent Euler transform control matching the legacy unsplit shape counts.
def euler(a,m):
    E=[1]
    for j in range(1,m+1):
        s=sum(sum(d*a[d] for d in range(1,k+1) if k%d==0)*E[j-k] for k in range(1,j+1))
        assert s%j==0
        E.append(s//j)
    return E[m]
r=[0,1]
for b in range(2,16):
    r.append(euler([2*x for x in r],b-1))
assert [sum(counts[b].values()) for b in range(1,16)]==r[1:]

def negative(m,leaf_refined,extra):
    return forests([(j,l,cap(j,l,c,leaf_refined)-j,w) for j in range(1,m+1)
                   for (l,c),w in counts[j].items()],m,m+extra if extra is not None else None)
h7=sorted((json.loads(x) for x in (previous/'inputs/GROUPS-H7.ndjson').read_text().splitlines()),key=lambda row:-int(row['w']))
h8={}
for f in sorted((previous/'inputs').glob('GROUPS-H8-*.ndjson')):
    for x in f.read_text().splitlines()[:-1]:
        d=json.loads(x)
        i=d['index']
        assert i not in h8 and {k:d[k] for k in ('sh','p','w')}==h7[i]
        h8[i]=d
assert set(h8)==set(range(len(h7)))
head={x['index']:x for x in map(json.loads,(previous/'ACCEPTED.ndjson').read_text().splitlines())}

# dp of anchored same-sign exact abstract forest profiles, degree capped at 2.
def queue_profiles(m):
    groups=[(j,l,cap(j,l,c,True)-j,w) for j in range(1,m+1) for (l,c),w in counts[j].items()]
    D={(0,0,0,0):1}
    for b,l,s,w in sorted(groups,key=lambda g:-g[2]):
        P=D.copy()
        for (mass,leaves,c,u),cnt in D.items():
            for t in range(1,(m-mass)//b+1):
                used=mass+t*b
                key=used,leaves+t*l,min(2,c+t),max(u,used+s)
                P[key]=P.get(key,0)+cnt*math.comb(w+t-1,t)
        D=P
    out=[[] for _ in range(m+1)]
    for (b,l,c,u),w in D.items():out[b].append((l,c,u,w))
    return out
Q=queue_profiles(13)
profiles={}
for b in (13,14):
    R=defaultdict(int); ccheck=defaultdict(int)
    for a in range(b):
        z=b-1-a
        for l,c,u,w in Q[a]:
            for l2,c2,v,w2 in Q[z]:
                d=min(2,c+c2); ell=l+l2
                ccheck[ell,d]+=w*w2
                R[ell,d,a,u,z,v]+=w*w2
    assert ccheck==counts[b]
    profiles[b]=R

def med(h):
    adj=[(i,j) for i in range(h) for j in range(i+2,h)]
    for mask in range(1<<len(adj)):
        out=[[int(i<j) for j in range(h)] for i in range(h)]
        for k,(i,j) in enumerate(adj):
            if mask>>k&1:out[i][j]=0;out[j][i]=1
        f=h*(h-1)//2-mask.bit_count()
        dp=[0]*(1<<h)
        for A in range(1<<h):
            for i in range(h):
                if A>>i&1:dp[A]=max(dp[A],dp[A^(1<<i)]+sum(out[i][j] for j in range(h) if A>>j&1))
        if dp[-1]!=f:continue
        dl=[2*sum(out[j][i] for j in range(i))-i for i in range(h)]
        dr=[2*sum(out[i][j] for j in range(i+1,h))-(h-i-1) for i in range(h)]
        yield out,dl,dr
patterns={}
for h in (4,):
    P=[]
    for out,dl,dr in med(h):
        opts=set()
        for p,q,r in permutations(range(h),3):
            if out[p][q] and out[r][q]:
                opts.add((tuple(dl[x] for x in (p,q,r)),tuple(dr[x] for x in (p,q,r))))
        P.append(tuple(sorted(opts)))
    assert len(P)==4
    patterns[h]=sorted(P,key=len)

def width(jobs,delta):
    ans=0; previous=0
    for offs,b in sorted(((2*s+delta[a],b) for a,b,s in jobs),reverse=True):
        previous+=b;ans=max(ans,2*previous+offs-1)
    return ans

@lru_cache(None)
def solve(L,R,h):
    M=49-h; live=(1<<(M+1))-1
    for opts in patterns[h]:
        cover=0
        for dl,dr in opts:
            a,b=width(L,dl),width(R,dr)
            if a+b<=M:cover|=(1<<(M-b+1))-(1<<a)
            if (cover&live)==live:break
        live&=cover
        if not live:return 0
    return live

# Independent four-seat enumeration and witness verification.
def brute_models():
    pairs=[(i,j) for i in range(4) for j in range(i+1,4)]
    result=[]
    perms=list(permutations(range(4)))
    for mask in range(64):
        o=[[0]*4 for _ in range(4)]
        for k,(i,j) in enumerate(pairs):
            o[i][j]=mask>>k&1
            o[j][i]=1-o[i][j]
        def score(p):
            return sum(o[p[i]][p[j]] for i in range(4) for j in range(i+1,4))
        if score(tuple(range(4)))==max(map(score,perms)):
            result.append(o)
    return result
brute=brute_models()
assert sorted(brute)==sorted(o for o,_,_ in med(4)) and len(brute)==4
@lru_cache(None)
def verify(L,R,l):
    r=45-l
    for o in brute:
        ok=False
        for p,q,w in permutations(range(4),3):
            if not(o[p][q] and o[w][q]):continue
            idx=(p,q,w)
            def lane(jobs,side):
                temp=[]
                for a,b,s in jobs:
                    i=idx[a]
                    if side==0:
                        count=(l+i+1)//2-sum(o[j][i] for j in range(i))
                    else:
                        count=(r+4-i)//2-sum(o[i][j] for j in range(i+1,4))
                    temp.append((count-s,b))
                cumulative=0
                for deadline,b in sorted(temp):
                    cumulative+=b
                    if cumulative>deadline:return False
                return True
            if lane(L,0) and lane(R,1):ok=True;break
        assert ok, (L,R,l,o)

def safer(x):
    return max(x[2],10) if x[0]==11 else x[2]
prev={x['index']:x for x in map(json.loads,(root/'RESULTS.ndjson').read_text().splitlines())}

def forest_exact_small(m):
    groups=sorted((j,l,cap(j,l,c,True)-j,w) for j in range(1,m+1) for (l,c),w in counts[j].items())
    out=[defaultdict(int) for _ in range(m+1)];out[0][(0,0,())]=1
    for j,l,s,w in groups:
        for a in range(m,j-1,-1):
            for k in range(1,a//j+1):
                for (ell,deg,jobs),cnt in out[a-k*j].items():
                    jj=tuple(sorted(jobs+((j,s),)*k))
                    out[a][ell+k*l,min(2,deg+k),jj]+=cnt*math.comb(w+k-1,k)
    return [list((l,d,x,w) for (l,d,x),w in o.items()) for o in out]
SM=forest_exact_small(6)

def capacity(jobs):
    used=0; u=0
    for b,s in sorted(jobs,key=lambda x:-x[1]):
        used+=b;u=max(u,used+s)
    return u
for m,modes in enumerate(SM):
    C=defaultdict(int)
    for l,d,jobs,w in modes:C[l,d,capacity(jobs)]+=w
    assert C=={(l,d,u):w for l,d,u,w in Q[m]}
heavy_specs={}; r_profile={}
for t in range(7,14):
    S=defaultdict(int); C=defaultdict(int)
    for tm in range(t):
        tp=t-1-tm
        for l,d,u,w in Q[tm]:
            for l2,d2,v,w2 in Q[tp]:
                S[l+l2,min(2,d+d2),tm,u,tp,v]+=w*w2
                C[l+l2,min(2,d+d2)]+=w*w2
    assert C==counts[t]
    heavy_specs[t]=S
for z in (13,14):
    D=defaultdict(int)
    for t in range(7,z):
        rem=z-1-t
        for (sl,sd,sm,su,sp,sv),sw in heavy_specs[t].items():
            hs=cap(t,sl,sd,True)-t
            for m in range(rem+1):
                p=rem-m
                for lm,dm,jm,wm in SM[m]:
                    for lp,dp,jp,wp in SM[p]:
                        for sign in (0,1): # 0 means s→r, 1 means r→s
                            xl=m+(t if sign==0 else 0);xr=p+(t if sign else 0)
                            lm0=capacity(jm+(((t,hs),) if sign==0 else ()))
                            rp0=capacity(jp+(((t,hs),) if sign else ()))
                            l=sl+lm+lp; d=min(2,1+dm+dp)
                            D[l,d,xl,lm0,xr,rp0,sign,m,capacity(jm),p,capacity(jp),sm,su,sp,sv]+=sw*wm*wp
    low=defaultdict(int)
    for key,w in D.items():low[key[:6]]+=w
    assert all(w<=profiles[z][key] for key,w in low.items())
    r_profile[z]=D
assert sum(r_profile[13].values())>0

pat={}
for h in (4,):
    C=[out for out,_,_ in med(h)]
    assert len(C)=={4:4,5:17,6:108}[h]
    for sign in (0,1):
        PP=[]
        for out,dl,dr in med(h):
            opts=set()
            for p,q,r,s in permutations(range(h),4):
                if out[p][q] and out[r][q] and (out[r][s] if sign else out[s][r]):
                    opts.add((tuple(dl[x] for x in (p,q,r,s)),tuple(dr[x] for x in (p,q,r,s))))
            PP.append(tuple(sorted(opts)))
        pat[h,sign]=sorted(PP,key=len)
@lru_cache(None)
def solve4(l,r,h,sign):
    maxw=49-h; live=(1<<(maxw+1))-1
    for opts in pat[h,sign]:
        cov=0
        for dl,dr in opts:
            A,B=width(l,dl),width(r,dr)
            if A+B<=maxw:cov|=(1<<(maxw-B+1))-(1<<A)
            if (cov&live)==live:break
        live&=cov
        if not live:return 0
    return live
@lru_cache(None)
def verify4(L,R,sign,left):
    right=45-left
    for o in brute:
        ok=False
        for p,q,r,s in permutations(range(4)):
            if not (o[p][q] and o[r][q] and (o[r][s] if sign else o[s][r])):continue
            idx=(p,q,r,s)
            def lane(jobs,side):
                T=[]
                for a,b,surplus in jobs:
                    i=idx[a]
                    if side==0:
                        count=(left+i+1)//2-sum(o[j][i] for j in range(i))
                    else:
                        count=(right+4-i)//2-sum(o[i][j] for j in range(i+1,4))
                    T.append((count-surplus,b))
                used=0
                for deadline,b in sorted(T):
                    used+=b
                    if used>deadline:return False
                return True
            if lane(L,0) and lane(R,1):ok=True;break
        assert ok,(L,R,sign,left,o)

def job(k,b,u):return [(k,b,u-b)] if b else []



def brute_general(h):
    ij=[(i,j) for i in range(h) for j in range(i+1,h)]
    pp=list(permutations(range(h)));ans=[]
    for mask in range(1<<len(ij)):
        z=[[0]*h for _ in range(h)]
        for k,(i,j) in enumerate(ij):
            z[i][j]=mask>>k&1;z[j][i]=1-z[i][j]
        def score(p):return sum(z[p[i]][p[j]] for i,j in ij)
        if score(tuple(range(h)))==max(map(score,pp)):ans.append(z)
    assert sorted(ans)==sorted(o for o,_,_ in med(h))
    return ans

def literal_lane(z,v,W,jobs,side):
    h=len(z); dd=[]
    for a,b,s in jobs:
        i=v[a]
        if side==0: count=(W+i+1)//2-sum(z[j][i] for j in range(i))
        else: count=(W+h-i)//2-sum(z[i][j] for j in range(i+1,h))
        dd.append((count-s,b))
    N=0
    for cutoff,b in sorted(dd):
        N+=b
        if N>cutoff:return False
    return True

B5=brute_general(5)
def core5(z,v,sign,kind):
    p,q,r,s,e=v
    a=v[kind//2]
    return z[p][q] and z[r][q] and (z[r][s] if sign else z[s][r]) and (z[e][a] if kind%2 else z[a][e])
@lru_cache(None)
def independent5(L,R,sign,kind,left):
    for z in B5:
        assert any(core5(z,v,sign,kind) and literal_lane(z,v,left,L,0) and
            literal_lane(z,v,44-left,R,1) for v in permutations(range(5))), (L,R,sign,kind,left,z)
p5={}
for sign in (0,1):
    for kind in range(8):
        inbound,anchor=kind%2,kind//2
        PP=[]
        for out,dl,dr in med(5):
            opts=set()
            for p,q,r,s,v in permutations(range(5)):
                if out[p][q] and out[r][q] and (out[r][s] if sign else out[s][r]) and (out[v][(p,q,r,s)[anchor]] if inbound else out[(p,q,r,s)[anchor]][v]):
                    opts.add((tuple(dl[x] for x in (p,q,r,s,v)),tuple(dr[x] for x in (p,q,r,s,v))))
            PP.append(tuple(sorted(opts)))
        p5[sign,kind]=sorted(PP,key=len);assert len(PP)==17
@lru_cache(None)
def solve5(l,r,sign,kind):
    maxw=44;live=(1<<(maxw+1))-1
    for opts in p5[sign,kind]:
        cov=0
        for dl,dr in opts:
            A,B=width(l,dl),width(r,dr)
            if A+B<=maxw:cov|=(1<<(maxw-B+1))-(1<<A)
            if (cov&live)==live:break
        live&=cov
        if not live:return 0
    return live

def key(o,i=0,k=None):
    if k is None:k=len(o)
    return tuple(o[a][b] for a in range(i,i+k) for b in range(a+1,i+k))
O4=list(med(4));O5=list(med(5));O6=list(med(6))
idx5={key(o):i for i,(o,_,_) in enumerate(O5)}
idx4={key(o):i for i,(o,_,_) in enumerate(O4)}
prev6=[0]*len(O5)
for o,_,_ in O6:prev6[idx5[key(o,1,5)]]|=1<<idx5[key(o,0,5)]
proj=[(idx4[key(o,0,4)],idx4[key(o,1,4)]) for o,_,_ in O5]
m4={}
m5={}
for sign in (0,1):
    m4[sign]=[];m5[sign]=[]
    for o,dl,dr in O4:
        P=set()
        for p,q,r,s in permutations(range(4)):
            if o[p][q] and o[r][q] and (o[r][s] if sign else o[s][r]):
                P.add((tuple(dl[x] for x in (p,q,r,s)),tuple(dr[x] for x in (p,q,r,s))))
        m4[sign].append(tuple(sorted(P)))
    for o,dl,dr in O5:
        K=[]
        for kind in range(8):
            P=set()
            for v in permutations(range(5)):
                if core5(o,v,sign,kind):
                    P.add((tuple(dl[x] for x in v),tuple(dr[x] for x in v)))
            K.append(tuple(sorted(P)))
        m5[sign].append(K)
def masks(L,R,W,opts):
    C=0
    for dl,dr in opts:
        a,b=width(L,dl),width(R,dr)
        if a+b<=W:C|=(1<<(W-b+1))-(1<<a)
    return C
def menus(LL,RR):
    K={}
    for kind in range(8):
        L0=list(LL);R0=list(RR)
        a0=kind//2
        if kind==1:
            L0.remove((0,9,0));L0.append((0,8,0))
        else:
            jobs=L0 if kind%2 else R0
            if (a0,1,0) not in jobs:continue
            jobs.remove((a0,1,0))
        LS=tuple(sorted(L0));RS=tuple(sorted(R0))
        K[kind]=(LS,RS)
    return K
@lru_cache(None)
def flexible(LL,RR,sign):
    KK=menus(LL,RR)
    M4=[masks(LL,RR,45,o) for o in m4[sign]]
    M=[]
    for x,((a,b),opts) in enumerate(zip(proj,m5[sign])):
        yes=M4[a]|(M4[b]>>1)
        for k,(l,r) in KK.items():yes|=masks(l,r,44,opts[k])
        M.append(yes)
    cur=(1<<len(O5))-1
    for cut in range(45):
        cur=sum(1<<i for i,mask in enumerate(M) if cur>>i&1 and not mask>>cut&1)
        if not cur:return True
        cur=sum(1<<j for j,p in enumerate(prev6) if p&cur)
    return False
old5={x['index']:x for x in map(json.loads,(prior5_source/'HEAVY.ndjson').read_text().splitlines())}
tot6=defaultdict(int);detail6=[]


# Refine each full rooted signed type by number of nonroot inward leaves
# (capped two), root source flag, and a witnessed nonroot source whose
# rooted subtree has order at least seven.
newcounts={1:{(1,0,0,1,0):1}}
def refine_side(m,sgn,queues):
    g=[]
    for b in range(1,m+1):
        for (l,d,I,Z,S),w in newcounts[b].items():
            si=min(2,I+(b==1 and sgn==0))
            ss=int(S or (sgn==0 and b>=7 and Z))
            g.append((b,l,cap(b,l,d,True)-b,si,ss,w))
    D={(0,0,0,0,0,0):1}
    for b,l,s,I,S,w in sorted(g,key=lambda x:-x[2]):
        E=D.copy()
        for (m0,l0,d0,i0,s0,u0),mult in D.items():
            for k in range(1,(m-m0)//b+1):
                use=m0+k*b
                key=use,l0+k*l,min(2,d0+k),min(2,i0+k*I),max(s0,S),max(u0,use+s) if queues else 0
                E[key]=E.get(key,0)+mult*math.comb(w+k-1,k)
        D=E
    P=[[] for _ in range(m+1)]
    for (m0,l,d,I,S,U),w in D.items():P[m0].append((l,d,I,S,U,w))
    return P
for b in range(2,15):
    A=refine_side(b-1,0,False);B=refine_side(b-1,1,False)
    N=defaultdict(int);marg=defaultdict(int)
    for n in range(b):
        for l,d,I,S,_,w in A[n]:
            for l2,d2,I2,S2,_,w2 in B[b-1-n]:
                K=l+l2,min(2,d+d2),min(2,I+I2),int(n==0),max(S,S2)
                N[K]+=w*w2;marg[K[:2]]+=w*w2
    assert marg==counts[b]
    newcounts[b]=N
refQ=[refine_side(13,s,True) for s in (0,1)]
for ref in refQ:
    for a,A in enumerate(ref):
        B=defaultdict(int)
        for l,d,I,S,u,w in A:B[l,d,u]+=w
        assert B=={(l,d,u):w for l,d,u,w in Q[a]}

def small_ref(m,side):
    groups=[]
    for b in range(1,m+1):
        for (l,d,I,Z,S),w in newcounts[b].items():
            groups.append((b,l,cap(b,l,d,True)-b,min(2,I+(b==1 and side==0)),w))
    D={(0,0,0,0,()):1}
    for b,l,s,I,w in groups:
        E=D.copy()
        for (m0,l0,d0,i0,J),mult in D.items():
            for k in range(1,(m-m0)//b+1):
                key=m0+k*b,l0+k*l,min(2,d0+k),min(2,i0+k*I),tuple(sorted(J+((b,s),)*k))
                E[key]=E.get(key,0)+mult*math.comb(w+k-1,k)
        D=E
    Q=[[] for _ in range(m+1)]
    for (m0,l,d,I,J),w in D.items():Q[m0].append((l,d,I,J,w))
    return Q
SMS=[small_ref(6,s) for s in (0,1)]
for sm in SMS:
    for i,VS in enumerate(sm):
        m=defaultdict(int)
        for l,d,I,J,w in VS:m[l,d,J]+=w
        assert m=={(l,d,J):w for l,d,J,w in SM[i]}
rs={}
for z in (13,14):
    N=defaultdict(int)
    for t in range(7,z):
        remaining=z-1-t
        for sm in range(t):
            sp=t-1-sm
            for sl0,sd0,si0,ss0,su,sw0 in refQ[0][sm]:
              for sl1,sd1,si1,ss1,sv,sw1 in refQ[1][sp]:
                sl=sl0+sl1;sd=min(2,sd0+sd1);si=min(2,si0+si1);ss=max(ss0,ss1)
                sw=sw0*sw1;hs=cap(t,sl,sd,True)-t
                for m in range(remaining+1):
                    p=remaining-m
                    for lm,dm,im,jm,wm in SMS[0][m]:
                      for lp,dp,ip,jp,wp in SMS[1][p]:
                        for sign in (0,1):
                            xl=m+(t if sign==0 else 0);xr=p+(t if sign else 0)
                            lm0=capacity(jm+(((t,hs),) if sign==0 else ()))
                            rp0=capacity(jp+(((t,hs),) if sign else ()))
                            l=sl+lm+lp; d=min(2,1+dm+dp)
                            I=min(2,si+im+ip);S=int(xl==0 or (sign==0 and sm==0) or ss)
                            N[l,d,xl,lm0,xr,rp0,sign,m,capacity(jm),p,capacity(jp),sm,su,sp,sv,I,S]+=sw*wm*wp
    marg=defaultdict(int)
    for k,w in N.items():marg[k[:-2]]+=w
    assert marg==r_profile[z]
    rs[z]=N

old6={x['index']:x for x in map(json.loads,(prior6_source/'FLEX.ndjson').read_text().splitlines())}
open28={x['index']:x for x in map(json.loads,(actualsrc/'RESIDUE.ndjson').read_text().splitlines())}
tot7=defaultdict(int);detail7=[]
tot5=defaultdict(int);detail5=[]
tot4=defaultdict(int)
prior4={x['index']:x for x in map(json.loads,(prior4_source/'RESULTS.ndjson').read_text().splitlines())}
for i,row in sorted(h8.items()):
    if i not in prev:continue
    B=max(row['p'],key=lambda x:x[0]);br,bl,bd,kids=B
    m=br-1-sum(x[0] for x in kids);ell=bl-sum(x[1] for x in kids)
    degree=[c for c in (1,2) if old_cap(br,bl+(c+len(kids)==1))-br==bd]
    allneg=negative(m,True,None);den=sum(allneg.get((ell,c),0) for c in degree)
    wt=int(row['w']);assert den>0 and wt%den==0
    scale=wt//den; oldthreshold=head.get(i,{}).get('extra',None)
    right=tuple(sorted([(0,x[0],safer(x)) for x in row['p'] if x is not B]+[(0,1,0)]+[(1,x[0],safer(x)) for x in kids]))
    RT=defaultdict(int);R5=defaultdict(int);R6=defaultdict(int);R7=defaultdict(int)
    for z in (13,14):
        if z>m:continue
        small=m-z
        if 1+small not in degree:continue
        LB=[(0,9,0)]+([(1,small,0)] if small else [])
        for (l,d,xl,lm0,xr,rp0,sign,a,au,b,bv,c,cu,e,ev,I,S),w in rs[z].items():
            if l+small!=ell:continue
            if oldthreshold is not None and max(cap(z,l,d,True),m)<=m+oldthreshold:continue
            W=w*scale
            if solve(tuple(sorted(LB+job(2,xl,lm0))),tuple(sorted(list(right)+job(2,xr,rp0))),4):
                RT['prior_portal']+=W;continue
            LL=tuple(sorted(LB+job(2,a,au)+job(3,c,cu)))
            RR=tuple(sorted(list(right)+job(2,b,bv)+job(3,e,ev)))
            assert sum(x[1] for x in LL+RR)==22
            RT['target']+=W
            for h in (4,):
                mask=solve4(LL,RR,h,sign)
                if mask:
                    verify4(LL,RR,sign,(mask&-mask).bit_length()-1)
                    RT['pass']+=W;RT['pass'+str(h)]+=W;RT['pass_sign'+str(sign)]+=W;break
            else:
                RT['miss']+=W;R5['target']+=W
                for kind in range(8):
                    L0=list(LL);R0=list(RR)
                    a0=kind//2
                    if kind==1:
                        L0.remove((0,9,0));L0.append((0,8,0))
                    else:
                        jobs=L0 if kind%2 else R0
                        if (a0,1,0) not in jobs:continue
                        jobs.remove((a0,1,0))
                    LS=tuple(sorted(L0));RS=tuple(sorted(R0))
                    assert sum(x[1] for x in LS+RS)==21
                    fit=solve5(LS,RS,sign,kind)
                    if fit:
                        independent5(LS,RS,sign,kind,(fit&-fit).bit_length()-1)
                        R5['pass']+=W;R5['kind'+str(kind)]+=W;break
                else:
                    R5['miss']+=W;R6['target']+=W
                    if flexible(LL,RR,sign):R6['pass']+=W
                    else:
                        R6['miss']+=W
                        if i in open28:
                            R7['target']+=W
                            if I+small>=2 and S:R7['pass']+=W
                            else:R7['miss']+=W
    assert RT['prior_portal']<=prev[i]['pass'] and RT['target']<=prev[i]['miss']
    assert RT['target']==RT['pass']+RT['miss']
    assert dict(RT)=={k:v for k,v in prior4[i].items() if k!='index'}
    assert R5['target']==RT['miss'] and R5['target']==R5['pass']+R5['miss']
    for k,w in RT.items():tot4[k]+=w
    for k,w in R5.items():tot5[k]+=w
    detail5.append((i,dict(R5)))
    assert dict(R5)=={k:v for k,v in old5[i].items() if k!='index'}
    assert R6['target']==R5['miss'] and R6['target']==R6['pass']+R6['miss']
    for k,w in R6.items():tot6[k]+=w
    detail6.append((i,dict(R6)))
    assert dict(R6)=={k:v for k,v in old6[i].items() if k!='index'}
    if i in open28:
        assert R7['target']<=open28[i]['open']
        assert R7['target']==R7['pass']+R7['miss']
        detail7.append((i,dict(R7)))
        for k,v in R7.items():tot7[k]+=v
assert len(detail5)==33 and tot5['target']==76480803 and tot5['pass']==11988794
assert tot7['target']==51714887 and tot7['pass']==32807507
if len(sys.argv)>2:
    pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps({'index':i,**x},sort_keys=True)+'\n' for i,x in detail7))
print('NEGATIVE MEDIUM REPAIR',dict(tot7))
