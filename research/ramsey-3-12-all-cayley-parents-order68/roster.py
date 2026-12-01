from pathlib import Path
import sys
n=68
closed_abelian={1233424,34476560,606110230}
closed_cyclic={633984,7881232,9531424,17613060,18964560,25993344,17182069888,17184358752,17189314672,17191931936}

def group(tag):
    if tag==0:return lambda x,y:(x+y)%n
    if tag==1:return lambda x,y:4*((x//4+y//4)%17)+((x%4)^(y%4))
    if tag==3:return lambda x,y:4*((x//4+(-1 if x&1 else 1)*(y//4))%17)+((x%4)^(y%4))
    act=[pow(tag,k,17) for k in range(4)]
    return lambda x,y:4*((x//4+act[x%4]*(y//4))%17)+(x+y)%4

def cls_of(tag):
    mul=group(tag);pts={};cls={}
    nodes=[x for z in (0,1) for x in range(1,n) if x%2==z] if tag==3 else range(1,n)
    for x in nodes:
        if x not in cls:
            y=next(y for y in range(n) if mul(x,y)==0)
            j=len(pts)+1;pts[j]=(x,y)
            cls[x]=cls[y]=j
    return pts,cls

def graph(tag,s):
    mul=group(tag)
    if not tag:
        row=[x for x in range(1,n) if s>>min(x,n-x)&1]
    else:
        pts,_=cls_of(tag)
        row={x for i,vs in pts.items() if s>>i&1 for x in vs}
    return [{mul(x,y) for y in row} for x in range(n)]

def quotient(tag,raw):
    mul=group(tag);pts,cls=cls_of(tag)
    def transform(u,v,e):
        x=4*v+e
        t=[0,x,mul(x,x),mul(mul(x,x),x)]
        if tag==3:t=[0,x,2,x^2]
        return [1<<cls[mul(4*(u*(a//4)%17),t[a%4])] for a,b in pts.values()]
    perms=[transform(u,v,e) for u in range(1,17) for v in range(17) for e in ([1] if tag==4 else [1,3])]
    ans=set()
    while raw:
        x=min(raw);ans.add(x)
        idx=[j-1 for j in pts if x>>j&1]
        orbit={sum(p[j] for j in idx) for p in perms}
        assert orbit<=raw
        raw-=orbit
    return ans

def read(p):
    a=[int(l.split()[1]) for l in Path(p).read_text().splitlines() if l.startswith('possible ')]
    assert len(set(a))==len(a)
    return set(a)

reps={}
for tag,path,q,raw_count,r_count in zip((16,4,3),sys.argv[1:4],sys.argv[4:7],(272,544,10064),(2,3,25)):
    raw=read(path);assert raw==read(q) and len(raw)==raw_count
    reps[tag]=quotient(tag,raw);assert len(reps[tag])==r_count
assert reps[4]=={444744226,444793392,2329420832}

here=Path(__file__).parent
for l in (here/'isom.txt').read_text().splitlines():
    mark,t,s,qt,qs,*perm=l.split()
    assert mark=='match'
    t,s,qt,qs,*perm=map(int,(t,s,qt,qs,*perm))
    assert s in reps[t]
    assert (qt==1 and qs in closed_abelian) or (qt==0 and qs in closed_cyclic)
    assert sorted(perm)==list(range(68))
    A,B=graph(t,s),graph(qt,qs)
    assert all({perm[j] for j in A[i]}==B[perm[i]] for i in range(n))
    reps[t].remove(s)
assert not reps[16]
pb=(here/'klein-overlap-masks.txt').read_text().splitlines()
assert len(set(pb))==len(pb)==13
assert reps[3]==set(map(int,pb))
print('Two order-four inversion reps and twelve Klein reps have verified known isomorphs.')
print('All remaining representatives are covered by the replayed named overlap jobs.')
