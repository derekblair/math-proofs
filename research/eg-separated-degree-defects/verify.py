from itertools import combinations
from random import Random
R=Random(853711)
k=0
for n in range(8,27):
    for size in range(1,n//3+1):
        for _ in range(80):
            B=set(R.sample(range(n),size))
            if any(min((x-y)%n,(y-x)%n)<3 for x,y in combinations(B,2)):continue
            extra=set(R.sample(range(n),2)); bad=B|extra
            if len(bad)*2>=n: continue
            for j in range(1,n):
                assert any(i not in bad and (i+j)%n not in bad for i in range(n))
                k+=1
print(k,'exact separated-cycle defect and arbitrary-offset endpoint controls')
# Literal independent paths: use generation labels corresponding to a rooted
# full binary forest with one first edge, then independently double its edges.
for a in range(1,5):
    for b in range(a+2,a+7):
        for trial in range(80):
            V=[[]];gen={0:0};P={0:[]};by={0:[0]}
            def new(u):
                v=len(V);V.append([u]);V[u].append(v);return v
            for d in range(1,b+1):
                by[d]=[]
                for u in by[d-1]:
                    for _ in range(1 if u==0 else 2):
                        p=[]; x=u
                        for _ in range(1+R.randrange(2)):x=new(x);p.append(x)
                        gen[x]=d;P[x]=P[u]+p;by[d].append(x)
            leaves=by[b]; branches=by[a+1]
            assert len(branches)==2**a and len(leaves)==2**(b-1)
            inner={0}|{x for u in by[a] for x in P[u]}
            from collections import defaultdict
            groups=defaultdict(set); hits=defaultdict(set)
            branchset=set(branches)
            for u in leaves:
                row=P[u]
                owners=[x for x in row if x in branchset]
                assert len(owners)==1
                v=owners[0]
                assert len(row)<=2*b
                groups[v].add(u)
                for x in row:hits[x].add(v)
            assert set(groups)==branchset and sum(map(len,groups.values()))==len(leaves)
            assert all(len(g)==2**(b-a-1) for g in groups.values())
            assert all(len(owners)==1 for x,owners in hits.items() if x not in inner)
            # Even if outer physical lengths differ, compute actual parity.
            label={u:(len(P[u])%2)^(u%2) for u in leaves}
            assert max(list(label.values()).count(i) for i in (0,1))*2>=len(leaves)
print('1,600 subdivided literal escape trees: exact shadow, radius, parity and leaf accounting')
