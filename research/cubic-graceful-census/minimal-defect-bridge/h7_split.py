"""Enumerate the two rooted 7-vertex pieces with a prescribed spectrum."""
from itertools import combinations
from collections import defaultdict
M=21
# u, x1, y1, z1, x2, y2, z2
edges=((0,1),(0,4),(1,2),(1,3),(2,3),(4,5),(4,6),(5,6),(2,5),(3,6))
order=(0,1,2,3,5,6,4)
back={v:[u for u in order[:order.index(v)] if (min(u,v),max(u,v)) in edges] for v in order}
vals=list(range(M+1))

def states(D,root_bound=range(M+1)):
    out=defaultdict(dict)
    E=sum(1<<d for d in D)
    label=[None]*7
    def go(i,used,ed):
        if i==7:
            assert ed==E
            out[label[0]].setdefault(used,tuple(label))
            return
        v=order[i]
        if i==0:
            cand=root_bound
        else:
            first=label[back[v][0]]
            cand=[]
            rem=E&~ed
            while rem:
                s=rem&-rem; rem^=s
                d=s.bit_length()-1
                if first>=d:cand.append(first-d)
                if first+d<=M:cand.append(first+d)
        for k in cand:
            if used>>k&1:continue
            row=ed
            for u in back[v]:
                bit=1<<abs(label[u]-k)
                if not E&bit or row&bit:break
                row|=bit
            else:
                label[v]=k
                go(i+1,used|1<<k,row)
    go(0,0,0)
    return out

def check(a,b,S):
    assert len(set(a+b))==14 and abs(a[0]-b[0])==13
    assert {abs(a[u]-a[v]) for u,v in edges}==set(range(1,13))-set(S)
    assert {abs(b[u]-b[v]) for u,v in edges}==set(range(14,22))|set(S)
    assert min(a+b)>=0 and max(a+b)<=21

assert sum(abs(i-j)==13 for i in vals for j in vals)==18
eligible=[z for z in vals if z<=8 or z>=13]
positive=[]
for S in combinations(range(1,13),2):
    hi=states(set(S)|set(range(14,22)),eligible)
    if not hi:continue
    lo=states(set(range(1,13))-set(S),eligible)
    yield_one=None
    for p,Ps in lo.items():
        for q in (p-13,p+13):
            for A,a in Ps.items():
                for B,b in hi.get(q,{}).items():
                    if not(A&B):
                        check(a,b,S)
                        yield_one=(a,b)
                        break
                if yield_one: break
            if yield_one: break
        if yield_one: break
    print(S, 'high',sum(map(len,hi.values())),'low',sum(map(len,lo.values())),'compatible',yield_one)
    if yield_one:positive.append(S)
print('positive split sets:',positive)
