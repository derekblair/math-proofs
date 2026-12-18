from functools import lru_cache
from itertools import permutations
import pathlib,sys,json,math
from collections import defaultdict
root=pathlib.Path(sys.argv[1])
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

tot4=defaultdict(int); detail4=[]
hmax=4
for i,row in sorted(h8.items()):
    if i not in prev:continue
    B=max(row['p'],key=lambda x:x[0]);br,bl,bd,kids=B
    m=br-1-sum(x[0] for x in kids);ell=bl-sum(x[1] for x in kids)
    degree=[c for c in (1,2) if old_cap(br,bl+(c+len(kids)==1))-br==bd]
    allneg=negative(m,True,None);den=sum(allneg.get((ell,c),0) for c in degree)
    wt=int(row['w']);assert den>0 and wt%den==0
    scale=wt//den; oldthreshold=head.get(i,{}).get('extra',None)
    right=tuple(sorted([(0,x[0],safer(x)) for x in row['p'] if x is not B]+[(0,1,0)]+[(1,x[0],safer(x)) for x in kids]))
    RT=defaultdict(int)
    for z in (13,14):
        if z>m:continue
        small=m-z
        if 1+small not in degree:continue
        LB=[(0,9,0)]+([(1,small,0)] if small else [])
        for (l,d,xl,lm0,xr,rp0,sign,a,au,b,bv,c,cu,e,ev),w in r_profile[z].items():
            if l+small!=ell:continue
            if oldthreshold is not None and max(cap(z,l,d,True),m)<=m+oldthreshold:continue
            W=w*scale
            if solve(tuple(sorted(LB+job(2,xl,lm0))),tuple(sorted(list(right)+job(2,xr,rp0))),4):
                RT['prior_portal']+=W;continue
            LL=tuple(sorted(LB+job(2,a,au)+job(3,c,cu)))
            RR=tuple(sorted(list(right)+job(2,b,bv)+job(3,e,ev)))
            assert sum(x[1] for x in LL+RR)==22
            RT['target']+=W
            for h in range(4,hmax+1):
                mask=solve4(LL,RR,h,sign)
                if mask:
                    verify4(LL,RR,sign,(mask&-mask).bit_length()-1)
                    RT['pass']+=W;RT['pass'+str(h)]+=W;RT['pass_sign'+str(sign)]+=W;break
            else:RT['miss']+=W
    assert RT['prior_portal']<=prev[i]['pass'] and RT['target']<=prev[i]['miss']
    assert RT['target']==RT['pass']+RT['miss']
    for k,w in RT.items():tot4[k]+=w
    detail4.append((i,dict(RT)))
assert len(detail4)==33 and tot4['target']==168135421 and tot4['pass']==91654618
assert tot4['pass']+tot4['miss']==tot4['target']
if len(sys.argv)>2:
    pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps({'index':i,**d},sort_keys=True)+'\n' for i,d in detail4))
print('LEDGER',len(detail4),'TARGET',tot4['target'],'CLOSED',tot4['pass'],'TARGET OPEN',tot4['miss'])
print('BY THIRD EDGE',[(s,tot4['pass_sign'+str(s)]) for s in (0,1)])
print('PREVIOUS OPEN',272961151,'ALL OPEN AFTER THIS',272961151-tot4['pass'])
print('SOLVER',solve4.cache_info())
print('INDEPENDENT ACCEPTED DEADLINES',verify4.cache_info())
