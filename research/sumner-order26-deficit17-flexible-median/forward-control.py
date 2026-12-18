from functools import lru_cache
from itertools import permutations
import pathlib,sys,json,math
from collections import defaultdict
oldsrc=pathlib.Path(sys.argv[1]);prev4=oldsrc/'Peter-Sumner-D17-N26-HeavyPortal';prev3=prev4/'Peter-Sumner-D17-N26-HiddenPortal'
previous=prev3/'Peter-Sumner-D17-N26-HeadPair'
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

prior3={x['index']:x for x in map(json.loads,(prev3/'RESULTS.ndjson').read_text().splitlines())}
prior4={x['index']:x for x in map(json.loads,(prev4/'RESULTS.ndjson').read_text().splitlines())}

def profiles_for(x):
    b,l,d,pos=x
    s=b-1-sum(a[0] for a in pos); t=l-sum(a[1] for a in pos)
    U=defaultdict(int)
    for ell,c,u,w in Q[s]:
        if ell==t and old_cap(b,l+(c+len(pos)==1))-b==d: U[s,u]+=w
    assert U
    return U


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

def core_ok(o,v,mode):
    p,q,r=v[:3]
    if not o[p][q] or not o[q][r]: return False
    if mode:
        anchor=(0,0,1,2,1,2)[mode-1]
        if mode in (1,3,4) and not o[(p,q,r)[anchor]][v[3]]:return False
        if mode in (2,5,6) and not o[v[3]][(p,q,r)[anchor]]:return False
    return True
BB={h:brute_general(h) for h in (3,4)}
@lru_cache(None)
def independent(L,R,mode,left):
    h=3 if mode==0 else 4
    for z in BB[h]:
        assert any(core_ok(z,p,mode) and literal_lane(z,p,left,L,0) and
            literal_lane(z,p,49-h-left,R,1) for p in permutations(range(h))), (L,R,mode,left,z)
models={}
for mode in range(7):
    h=3 if mode==0 else 4
    MM=[]
    for o,dl,dr in med(h):
        vals=set()
        for v in permutations(range(h)):
            p,q,r=v[:3]
            if not o[p][q] or not o[q][r]:continue
            if mode:
                anchor=(0,0,1,2,1,2)[mode-1]
                if mode in (1,3,4) and not o[(p,q,r)[anchor]][v[3]]:continue
                if mode in (2,5,6) and not o[v[3]][(p,q,r)[anchor]]:continue
            vals.add((tuple(dl[x] for x in v),tuple(dr[x] for x in v)))
        MM.append(tuple(sorted(vals)))
    assert len(MM)=={3:2,4:4}[h]
    models[mode]=(h,sorted(MM,key=len))
@lru_cache(None)
def test(L,R,mode):
    h,MM=models[mode]
    M=49-h;live=(1<<(M+1))-1
    for vv in MM:
        yes=0
        for dl,dr in vv:
            a,b=width(L,dl),width(R,dr)
            if a+b<=M:yes|=(1<<(M-b+1))-(1<<a)
            if yes&live==live:break
        live&=yes
        if not live:return 0
    return live

def LL(i,a,u):return [(i,a,u-a)] if a else []

def key(o,i=0,k=None):
    if k is None:k=len(o)
    return tuple(o[a][b] for a in range(i,i+k) for b in range(a+1,i+k))
B={h:list(med(h)) for h in (3,4,5,6)}
idx={h:{key(o):i for i,(o,_,_) in enumerate(B[h])} for h in (3,4,5)}
prior=[0]*len(B[5])
for o,_,_ in B[6]:prior[idx[5][key(o,1,5)]]|=1<<idx[5][key(o,0,5)]
proj={h:[tuple(idx[h][key(o,i,h)] for i in range(6-h)) for o,_,_ in B[5]] for h in (3,4)}
opts={}
for mode in range(7):
    h=3 if mode==0 else 4
    P=[]
    for o,dl,dr in B[h]:
        rows=set()
        for v in permutations(range(h)):
            if core_ok(o,v,mode):rows.add((tuple(dl[x] for x in v),tuple(dr[x] for x in v)))
        P.append(tuple(sorted(rows)))
    opts[mode]=P
def masksF(L,R,W,O):
    ans=0
    for dl,dr in O:
        a,b=width(L,dl),width(R,dr)
        if a+b<=W:ans|=(1<<(W-b+1))-(1<<a)
    return ans
@lru_cache(None)
def walk(available):
    C=[0]*len(B[5])
    for mode,L,R in available:
        h=3 if mode==0 else 4
        M=[masksF(L,R,49-h,opt) for opt in opts[mode]]
        for i,p in enumerate(proj[h]):
            for k,j in enumerate(p): C[i]|=M[j]>>k
    cur=(1<<len(C))-1
    for cut in range(45):
        cur=sum(1<<i for i,mask in enumerate(C) if cur>>i&1 and not mask>>cut&1)
        if not cur:return True
        cur=sum(1<<j for j,p in enumerate(prior) if p&cur)
    return False
old={x['index']:x for x in map(json.loads,(oldsrc/'FORWARD.ndjson').read_text().splitlines())}
tf=defaultdict(int);df=[]

tot=defaultdict(int);results=[]
for i,row in sorted(h8.items()):
    if row['result']!='open':continue
    x=max(row['p'],key=lambda a:a[0])
    b,l,d,kids=x
    if not kids:continue
    y=max(kids,key=lambda a:a[0]);c,lc,dc,cz=y
    if c<8:continue
    assert b>=9 and sum(a[0]==b for a in row['p'])==1 and sum(a[0]==c for a in kids)==1
    assert i not in prior3 and i not in prior4
    target=int(row['w'])
    XP=profiles_for(x); YP=profiles_for(y)
    den=sum(XP.values())*sum(YP.values())
    assert den>0 and target%den==0
    m0=target//den
    extra=head.get(i,{}).get('extra',None)
    if extra is not None:assert head[i]['hidden_types']==sum(XP.values()) and head[i]['scale']==sum(YP.values())*m0
    RH=[(0,a[0],safer(a)) for a in row['p'] if a is not x]+[(1,a[0],safer(a)) for a in kids if a is not y]+[(2,a[0],safer(a)) for a in cz]
    ctot=defaultdict(int);nf=defaultdict(int)
    for (a,au),XW in XP.items():
        if extra is not None and au<=a+extra:continue
        for (k,ku),YW in YP.items():
            w=XW*YW*m0
            left=LL(1,a,au)+LL(2,k,ku)
            ctot['target']+=w
            available=[]
            for mode in range(7):
                Li=[(0,8 if mode==2 else 9,0)]+left.copy()
                Ri=RH+([(0,1,0)] if mode!=1 else [])
                if mode in (3,4):
                    job=(mode-2,1,0)
                    if job not in Ri:continue
                    Ri.remove(job)
                if mode in (5,6):
                    xz = x if mode==5 else y
                    zz = a if mode==5 else k
                    zc = au if mode==5 else ku
                    if zz==0 or xz[1]-sum(v[1] for v in xz[3])!=zz or zc!=zz:continue
                    Li.remove((mode-4,zz,0))
                    if zz>1:Li.append((mode-4,zz-1,0))
                L=tuple(sorted(Li));R=tuple(sorted(Ri))
                assert sum(a[1] for a in L+R)==(23 if mode==0 else 22)
                available.append((mode,L,R))
                fit=test(L,R,mode)
                if fit:
                    independent(L,R,mode,(fit&-fit).bit_length()-1)
                    ctot['pass']+=w;ctot['mode'+str(mode)]+=w;break
            else:
                ctot['miss']+=w;nf['target']+=w
                if walk(tuple(available)):nf['pass']+=w
                else:nf['miss']+=w
    assert ctot['target']==target-head.get(i,{}).get('closed',0), (i,ctot,target)
    assert ctot['target']==ctot['pass']+ctot['miss']
    results.append((i,dict(ctot)))
    assert dict(ctot)=={k:v for k,v in old[i].items() if k!='index'}
    assert nf['target']==ctot['miss'] and nf['target']==nf['pass']+nf['miss']
    df.append((i,dict(nf)))
    for k,v in nf.items():tf[k]+=v
    for k,w in ctot.items():tot[k]+=w
assert len(results)==55 and tot['target']==74834252 and tot['pass']==25682379
assert tf['target']==49151873 and tf['pass']==0
print('FLEXIBLE FORWARD',dict(tf),walk.cache_info())
