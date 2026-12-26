"""Independent literal input, signed cohort and successful receipt joins."""
from itertools import combinations,permutations
from collections import Counter
import json,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 31; d=N-16; host=2*N-3
def bits(a):
    while a:
        l=a&-a; a^=l; yield l.bit_length()-1
def models(h):
    extras=[(i,j) for i,j in combinations(range(h),2) if j>i+1]
    perm=list(permutations(range(h)))
    O=[tuple((p[i],p[j]) for i,j in combinations(range(h),2)) for p in perm]
    n=0
    for x in range(1<<len(extras)):
        backwards={edge for k,edge in enumerate(extras) if x>>k&1}
        f=lambda a,b:a<b and (a,b) not in backwards or a>b and (b,a) in backwards
        val=h*(h-1)//2-len(backwards)
        if all(sum(f(a,b) for a,b in o)<=val for o in O):n+=1
    return n
rc=json.load(open('SOLVE.json'))
assert rc['count']==rc['pass']==200214 and not rc['open']
hcounts={int(h):models(int(h)) for h in rc['hist']}
targets={2:161660,3:14350,4:11583,5:6030,6:6591}
xs={e:set() for e in targets}
for line in open('OUTWARD.ndjson'):
    x=json.loads(line);e=14-x['t'];r=tuple(x['s'])
    assert r not in xs[e]
    xs[e].add(r)
stats=Counter();roots=set();hist=Counter();cohort=Counter();width=Counter()
for line,C in zip(open('INPUT.ndjson'),rc['certs'],strict=True):
    x=json.loads(line); A=x['adj'];O=x['out'];e=x['e']
    assert C['e']==e and len(A)==len(O)==N
    for u,(a,o) in enumerate(zip(A,O)):
        assert 0<=o<1<<N and 0<a<1<<N and not (a>>u&1) and not (o&~a)
        for v in bits(a):
            assert A[v]>>u&1 and (o>>v&1)+(O[v]>>u&1)==1
    assert sum(a.bit_count() for a in A)==2*(N-1)
    def code(v,p):
        stack=[]
        for w in bits(A[v]):
            if w!=p:
                k,n=code(w,v);stack.append((('+' if O[v]>>w&1 else '-')+k,n))
        return '('+''.join(sorted(k for k,n in stack))+')',1+sum(n for k,n in stack)
    K,size=code(0,-1);assert size==N
    assert C['key']==K and K not in roots;roots.add(K)
    P=[code(v,0) for v in range(N) if O[0]>>v&1]
    assert ('()',1) in P;P.remove(('()',1))
    w=tuple(sorted(k for k,n in P))
    assert w in xs[e] and sum(n for k,n in P)==14-e
    Q=[code(v,0) for v in range(N) if O[v]&1]
    assert len(Q)==d and sum(n-1 for k,n in Q)==e
    cohort[e,w]+=1;stats[e]+=1
    h,L,R=C['h'],C['L'],C['R'];hist[h]+=1
    assert h+L+R==host and min(L,R)>=0 and C['checked']==hcounts[h]
    assert 1<=C['cache']
    width[h,L,R]+=1
assert dict(stats)==targets
assert dict(hist)=={int(k):n for k,n in rc['hist'].items()}
assert sum(hcounts[h]*n for h,n in hist.items())==rc['comparisons']
assert all({cohort[e,x] for x in R}=={[4,10,81,402,2197][e-2]} for e,R in xs.items())
print('literal join',dict(sorted(stats.items())),'unique normalized trees',len(roots))
print('independent median word counts',sorted(hcounts.items()))
print('certificates by h',sorted(hist.items()),'model/tree checks',rc['comparisons'])
print('host splits',sorted(width.items()))
print('SUMNER DEFICIT16 LOW-EXCESS EXACT PASS')
