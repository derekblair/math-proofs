import json,sys
from pathlib import Path
from collections import Counter
from itertools import permutations
from cube_model import Q8,verify_cube
def read(name):return json.loads(Path(name).read_text())
def measure(vals):
    S=frozenset(map(tuple,vals));verify_cube(S)
    deg=Counter({x:0 for x in range(256)})
    for a,b in S:deg[a]+=1;deg[b]+=1
    return S,deg,Counter(deg.values()),Counter(len(S&q) for q in Q8)
prior=measure(read(sys.argv[1])); assert min(prior[1].values())==5
news=[measure(L) for L in read(sys.argv[2])]
for S,deg,dh,qh in news:
    assert dh=={4:1,5:170,6:85} and qh=={1:295,2:12,3:1485}
    print('new degree histogram',dict(sorted(dh.items())),'square histogram',dict(sorted(qh.items())))
A,degA,*_=news[0]; B,degB,*_=news[1]
u=next(x for x in degA if degA[x]==4); v=next(x for x in degB if degB[x]==4)
Acenter=[x^u for x in range(256)]
for p in permutations(range(8)):
    if any(degA[u^(1<<j)]!=degB[v^(1<<p[j])] for j in range(8)):continue
    P=[0]*256
    for z in range(1,256):
        bit=z&(-z);P[z]=P[z^bit]|1<<p[bit.bit_length()-1]
    f=[v^P[z] for z in Acenter]
    if any(degA[x]!=degB[f[x]] for x in range(256)):continue
    if all(tuple(sorted((f[x],f[y]))) in B for x,y in A):
        print('cube-isomorphic via',p,'xor mask',f[0]);break
else:print('no cube automorphism maps the two new states')
def refinement(S,d):
    H=[[] for _ in range(256)]
    for x,y in S:H[x].append(y);H[y].append(x)
    return Counter((d[i],tuple(sorted(d[j] for j in H[i]))) for i in range(256))
rA,rB=refinement(A,degA),refinement(B,degB)
assert rA!=rB
for t in sorted(rA.keys()|rB.keys()):
    if rA[t]!=rB[t]:print('refined degree signature',t,'counts',rA[t],rB[t])
