"""Audit complete dual rooted coverage and independently check log boundaries."""
from collections import Counter, defaultdict
from itertools import zip_longest
import sys

if len(sys.argv) != 4:
    raise SystemExit('audit.py LABELS PRIMARY.log ALTERNATE.log')
names=('primary','alternate')
types=[Counter(),Counter()]
metrics=[[0]*4,[0]*4]
support=Counter()
verdicts=defaultdict(Counter)
progress=[0,0]
fallback_agree=0
seen=set()

def rowcheck(row, case, label):
    assert len(row)==15
    i,l,st, *rest=row
    assert (i,l)==(case,label)
    d0,d1,d2,d3,a,b,mask,probes,links,walks,tri,qu=rest
    D=(d0,d1,d2,d3)
    assert st in (0,1,2) and a in (4,6,8,10) and 0<=mask<=15
    assert all(v>=-1 for v in D) and probes>=0
    assert 0<=tri<=walks and links>=0 and not qu
    aidx=(a-4)//2
    if st<2:
        assert b==-1 and links==walks==tri==0
        if st==0:
            assert D[aidx]==0
        else:
            assert mask>>aidx&1 and D[aidx]>0
            assert probes>=D[aidx]**2
    else:
        assert all(n>0 for n in D)
        lo=sorted(range(4),key=lambda j:(D[j],j))
        assert (a,b)==tuple(4+2*j for j in lo[:2])
        assert links>0 or walks==tri==0
    return st,D,rest[-4:]

for case,group in enumerate(zip_longest(*(open(p) for p in sys.argv[1:]))):
    assert all(v is not None for v in group)
    lab,pa,aa=(list(map(int,x.split())) for x in group)
    assert len(lab)==3
    i,s,t=lab
    assert i==case and 0<=s<151 and 0<=t<1000
    support[s]+=1
    seen.add((s,t))
    x,y=(rowcheck(row,case,s) for row in (pa,aa))
    for j,(st,D,M) in enumerate((x,y)):
        types[j][st]+=1
        verdicts[s][j,st]+=1
        progress[j]+=sum(n>=0 for n in D)
        for k,n in enumerate(M):metrics[j][k]+=n
    assert all(a==b for a,b in zip(x[1],y[1]) if a>=0 and b>=0)
    if x[0]==y[0]==2:
        assert x[2]==y[2]
        fallback_agree+=1

n=sum(support.values())
assert n==156954 and len(support)==60
assert all(sum(v.values())==n for v in types)
for s,k in sorted(support.items()):
    v=verdicts[s]
    print(s,k,*(v[j,t] for j in range(2) for t in range(3)))
for j,name in enumerate(names):
    print(name,'rejection types 0,1,2',*(types[j][t] for t in range(3)),
          'domains seen',progress[j], 'links/walks/triangles/quartets', *metrics[j])
print('joint fallback independent totals equal',fallback_agree)
print('eligible free representatives',n,'support cohorts',len(support),'occupied skeletons',len(seen))
