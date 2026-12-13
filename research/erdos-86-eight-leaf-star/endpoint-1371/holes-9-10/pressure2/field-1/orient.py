from itertools import permutations,combinations
import json,sys
def permute(x,p):return sum((x>>i&1)<<j for i,j in enumerate(p))
def axes(x):return [i for i in range(8) if x>>i&1]
G=[]
for p0 in permutations(range(3,8)):
    p=(0,1,2,*p0)
    q=(1,0,2,*p0)
    for a,t in ((p,0),(q,3)):
        row=tuple(permute(x,a)^t for x in range(256))
        assert all(row[x]==x for x in (1,2,5))
        G.append(row)
assert len(set(G))==240
def normal(W,x,ab):
    h,b=ab
    if (h^x).bit_count()!=1:h,b=b,h
    d=axes(h^b);e=axes(h^x);assert len(d)==2 and len(e)==1 and e[0] not in d
    order=(*d,*e,*[i for i in range(8) if i not in d+e])
    direct=tuple(order.index(i) for i in range(8))
    off=permute(h,direct)^1
    assert not off.bit_count()%2
    conv={permute(y,direct)^off for y in W}
    assert 1 in conv and 2 in conv and permute(x,direct)^off==5
    return min(bytes(sorted(g[y] for y in conv)) for g in G)
if __name__=='__main__':
    ans={}
    count=0
    for row in open(sys.argv[1]):
        s,t=row.split(':'); W=list(map(int,s.split()))
        assert len(W)==len(set(W))==19 and sum(x.bit_count()%2 for x in W)==10
        pairs=[(a,b) for a,b in combinations(W,2) if (a^b).bit_count()==2]
        assert len(pairs)==1 and all(x.bit_count()%2 for x in pairs[0])
        assert all((a^b).bit_count()>=2 for a,b in combinations(W,2))
        for x in map(int,t.split()):
            c=normal(W,x,pairs[0])
            ans[c]=ans.get(c,0)+1
            count+=1
    print('unresolved labeled pairs',count,'orbits',len(ans),file=sys.stderr)
    for a in sorted(ans):
        print(' '.join(map(str,a)),':',ans[a])
