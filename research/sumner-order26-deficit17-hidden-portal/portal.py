from functools import lru_cache
from itertools import permutations
import pathlib,sys,json,math
from collections import defaultdict
previous=pathlib.Path(sys.argv[1])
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

tot=defaultdict(int); detail=[]; solveM=4
for i,row in sorted(h8.items()):
    if row['result']!='open':continue
    B=max(row['p'],key=lambda x:x[0]); br,bl,bd,kids=B
    m=br-1-sum(x[0] for x in kids)
    if m<13:continue
    assert br>=14 and len([x for x in row['p'] if x[0]==br])==1
    ell=bl-sum(x[1] for x in kids)
    degree=[c for c in (1,2) if old_cap(br,bl+(c+len(kids)==1))-br==bd]
    allneg=negative(m,True,None)
    den=sum(allneg.get((ell,c),0) for c in degree)
    weight=int(row['w'])
    assert den>0 and weight%den==0
    scale=weight//den
    oldthreshold=head.get(i,{}).get('extra',None)
    if oldthreshold is not None:
        assert head[i]['hidden_types']==den and head[i]['scale']==scale
        assert head[i]['closed']==sum(negative(m,True,oldthreshold).get((ell,c),0) for c in degree)*scale
    jobs=tuple(sorted([(0,x[0],safer(x)) for x in row['p'] if x is not B]+[(0,1,0)]+[(1,x[0],safer(x)) for x in kids]))
    rowt=defaultdict(int)
    for z in (13,14):
        if z>m:continue
        small=m-z
        if 1+small not in degree:continue
        for (l,d,a,u,b,v),w in profiles[z].items():
            if l+small!=ell:continue
            if oldthreshold is not None and max(cap(z,l,d,True),m)<=m+oldthreshold:
                rowt['already']+=w*scale;continue
            LL=tuple(sorted([(0,9,0)]+([(1,small,0)] if small else [])+([(2,a,u-a)] if a else [])))
            RR=tuple(sorted(list(jobs)+([(2,b,v-b)] if b else [])))
            assert sum(x[1] for x in LL+RR)==23
            rowt['target']+=w*scale
            rowt['target'+str(z)]+=w*scale
            for h in range(4,solveM+1):
                possible=solve(LL,RR,h)
                if possible:
                    verify(LL,RR,(possible&-possible).bit_length()-1)
                    rowt['pass']+=w*scale
                    rowt['pass_z'+str(z)]+=w*scale
                    rowt['pass'+str(h)]+=w*scale;break
            else:rowt['miss']+=w*scale
    for k,w in rowt.items():tot[k]+=w
    assert rowt['miss']+rowt['pass']==rowt['target']
    assert rowt['target']+head.get(i,{}).get('closed',0)<=weight
    detail.append((i,dict(rowt)))
assert len(detail)==len(set(i for i,_ in detail))
assert tot['target']==208788688 and tot['pass']==36879603 and tot['miss']==171909085
assert tot['target']==tot['pass']+tot['miss']
assert len(detail)==33 and sum(x['pass']>0 for _,x in detail)==29
if len(sys.argv)>2:
    pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps({'index':i,**d},sort_keys=True)+'\n' for i,d in detail))
print('LEDGER',len(detail),'TARGET',tot['target'],'CLOSED',tot['pass'],'TARGET OPEN',tot['miss'])
print('BY HIDDEN ORDER',[(z,tot['target'+str(z)],tot['pass_z'+str(z)]) for z in (13,14)])
print('PREVIOUS OPEN',309840754,'ALL OPEN AFTER THIS',309840754-tot['pass'])
print('SOLVER',solve.cache_info())
print('INDEPENDENT ACCEPTED DEADLINES',verify.cache_info())
