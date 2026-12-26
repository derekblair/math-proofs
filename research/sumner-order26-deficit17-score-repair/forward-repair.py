from functools import lru_cache
from itertools import permutations
import pathlib,sys,json,math
from collections import defaultdict
start=pathlib.Path(sys.argv[1]);old6=start/'Peter-Sumner-D17-N26-FlexibleMedian';old5=old6/'Peter-Sumner-D17-N26-ExteriorInsertion'
prev4=old5/'Peter-Sumner-D17-N26-HeavyPortal';prev3=prev4/'Peter-Sumner-D17-N26-HiddenPortal'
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


priorf={x['index']:x for x in map(json.loads,(old5/'FORWARD.ndjson').read_text().splitlines())}
open28={x['index']:x for x in map(json.loads,(start/'RESIDUE.ndjson').read_text().splitlines())}
SX=defaultdict(int);DX=[]
def flag_profiles(x):
    b,l,d,pos=x
    s=b-1-sum(a[0] for a in pos);t=l-sum(a[1] for a in pos)
    T=defaultdict(int)
    for ell,c,I,S,u,w in refQ[0][s]:
        if ell==t and old_cap(b,l+(c+len(pos)==1))-b==d:T[s,u,I,S]+=w
    marg=defaultdict(int)
    for (m,u,I,S),w in T.items():marg[m,u]+=w
    assert marg==profiles_for(x)
    return T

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
    XP=flag_profiles(x); YP=flag_profiles(y)
    den=sum(XP.values())*sum(YP.values())
    assert den>0 and target%den==0
    m0=target//den
    extra=head.get(i,{}).get('extra',None)
    if extra is not None:assert head[i]['hidden_types']==sum(XP.values()) and head[i]['scale']==sum(YP.values())*m0
    RH=[(0,a[0],safer(a)) for a in row['p'] if a is not x]+[(1,a[0],safer(a)) for a in kids if a is not y]+[(2,a[0],safer(a)) for a in cz]
    ctot=defaultdict(int);nx=defaultdict(int)
    for (a,au,I,S),XW in XP.items():
        if extra is not None and au<=a+extra:continue
        for (k,ku,II,SS),YW in YP.items():
            w=XW*YW*m0
            left=LL(1,a,au)+LL(2,k,ku)
            ctot['target']+=w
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
                fit=test(L,R,mode)
                if fit:
                    independent(L,R,mode,(fit&-fit).bit_length()-1)
                    ctot['pass']+=w;ctot['mode'+str(mode)]+=w;break
            else:
                ctot['miss']+=w
                if i in open28:
                    nx['target']+=w
                    if I+II>=2 and (S or SS):nx['pass']+=w
                    else:nx['miss']+=w
    assert ctot['target']==target-head.get(i,{}).get('closed',0), (i,ctot,target)
    assert ctot['target']==ctot['pass']+ctot['miss']
    results.append((i,dict(ctot)))
    assert dict(ctot)=={k:v for k,v in priorf[i].items() if k!='index'}
    if i in open28:
        assert nx['target']<=open28[i]['open']
        assert nx['target']==nx['pass']+nx['miss']
        DX.append((i,dict(nx)))
        for k,w in nx.items():SX[k]+=w
    for k,w in ctot.items():tot[k]+=w
assert len(results)==55 and tot['target']==74834252 and tot['pass']==25682379
assert SX['target']==42538819 and SX['pass']==14379838
if len(sys.argv)>2:
    pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps({'index':i,**x},sort_keys=True)+'\n' for i,x in DX))
print('FORWARD MEDIUM REPAIR',dict(SX))
