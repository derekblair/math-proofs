#!/usr/bin/env python3
"""Disjoint head-pair closures for the actual left-aware n26-d8 width-8 residual."""
from collections import defaultdict
import json, math, pathlib, sys

def old_cap(b,l):
    if b<=2:return b
    if l==2:return b+(b in (3,5,7))
    if l==3 and b>=5:return b+1
    return min(31 if b==16 else 2*b-2,(3*(b+l))//2-2)
def cap(b,l,c,profile):
    u={1:1,16:31}.get(b,2*b-2)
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
for b in range(2,17):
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
for b in range(2,17):
    r.append(euler([2*x for x in r],b-1))
assert [sum(counts[b].values()) for b in range(1,17)]==r[1:]

def negative(m,leaf_refined,extra):
    return forests([(j,l,cap(j,l,c,leaf_refined)-j,w) for j in range(1,m+1)
                   for (l,c),w in counts[j].items()],m,m+extra if extra is not None else None)

root=pathlib.Path(sys.argv[1])
h7=[json.loads(x) for x in (root/'GROUPS-H7.ndjson').read_text().splitlines()]
h7.sort(key=lambda row:-int(row['w']))
h8={}
for f in sorted(root.glob('GROUPS-H8-*.ndjson')):
    rows=[json.loads(x) for x in f.read_text().splitlines()]
    for row in rows[:-1]:
        i=row['index']
        assert i not in h8
        assert {k:row[k] for k in ('sh','p','w')}==h7[i]
        h8[i]=row
    assert rows[-1]['count']==len(rows)-1
assert set(h8)==set(range(len(h7))) and len(h7)==1378
print('H7 raw',sum(int(x['w']) for x in h7))
raw8=sum(int(x['w']) for x in h8.values() if x['result']=='open')
print('H8 raw',raw8,'profiles',sum(x['result']=='open' for x in h8.values()))

def run(refined):
    accepted=defaultdict(int)
    fully=partly=0
    records=[]
    full=[negative(m,refined,None) for m in range(16)]
    good={extra:[negative(m,refined,extra) for m in range(16)] for extra in (7,8)}
    for b in range(8,17):
        for i,row in h8.items():
            if row['result']!='open':continue
            big=[x for x in row['p'] if x[0]==b]
            if len(big)!=1:continue
            B=big[0]
            children=B[3]
            # Separate from ALL scaled score-repair criteria, not just hidden-only.
            if row['sh'] in ('1+15','16'):continue
            m=b-1-sum(x[0] for x in children)
            l,d=B[1:3]
            lneg=l-sum(x[1] for x in children)
            assert m>=0 and lneg>=0
            right=16-m
            pjobs=[x for x in row['p'] if x is not B]+[[1,1,0,[]]]
            qjobs=children
            def right_ok(bonus):
                safes=lambda x: ({1:1,16:31}.get(x[0],2*x[0]-2)-x[0]) if not refined else (x[2])
                jobs=[(x[0],safes(x)+bonus) for x in pjobs]+[(x[0],safes(x)) for x in qjobs]
                ri=0
                for b1,s1 in sorted(jobs,key=lambda x:-x[1]):
                    ri+=b1
                    if ri+s1>right:return False
                assert ri==right
                return True
            extra=8 if right_ok(1) else 7 if right_ok(0) else None
            if extra is not None:
                rootdegs=[c for c in (0,1,2) if old_cap(b,l+(c+len(children)==1))-b==d]
                den=sum(full[m].get((lneg,c),0) for c in rootdegs)
                num=sum(good[extra][m].get((lneg,c),0) for c in rootdegs)
                assert 0<=num<=den and den>0
                w=int(row['w'])
                assert w%den==0,(i,w,den,row)
                if num:
                    gained=w//den*num
                    accepted[row['sh']]+=gained
                    fully+=gained==w
                    partly+=gained!=w
                    records.append(dict(index=i,shape=row['sh'],branch=b,negative_mass=m,
                        negative_leaves=lneg,extra=extra,hidden_types=den,
                        accepted_hidden_types=num,scale=w//den,closed=gained,open=w-gained))
    print(('leaf-refined' if refined else 'size-only'),dict(sorted(accepted.items())),
          'closed',sum(accepted.values()),'remaining',raw8-sum(accepted.values()),'full profiles',fully,'partial profiles',partly)
    if refined and len(sys.argv)>2:
        pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps(row,sort_keys=True)+'\n' for row in sorted(records,key=lambda x:x['index'])))
run(False)
run(True)
