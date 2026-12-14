from collections import Counter
from itertools import combinations
from magnus import INITIAL,step,meet

WORD=(1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0)
def inverse(t):return tuple(-v for v in reversed(t))
u=(1,1,-2,-1,2,-1);v=(-1,-2,1,2)
g=tuple((e if i%2==0 else -e) for i,e in enumerate(WORD) if e)
assert g[1:]+g[:1]==u+v+inverse(u)+inverse(v)
for seq in (u,v):
    assert all(seq.count(k)==seq.count(-k) for k in (1,2))

states=[INITIAL]
for k in WORD: states.append(step(states[-1],k))
assert len(states)==33 and len(set(states[:-1]))==32 and states[0]==states[-1]

diffs=Counter();windings=Counter()
for (u,x,y,f),(v,a,b,g) in combinations(states[:-1],2):
    if u!=v:continue
    if (x,y)!=(a,b):
        i,j=a-x,b-y
        windings[i,j]+=1
        assert abs(i)+abs(j)<=4
        continue
    flow=Counter(dict(g));flow.subtract(dict(f))
    flow={k:n for k,n in flow.items() if n}
    cells=[]
    for i in {i for i,j,c in flow if c==1}:
        J=[j for j0,j,c in flow if c==1 and j0==i]
        f0=0
        for j in range(min(J),max(J)+1):
            f0+=flow.get((i,j,1),0)
            if f0:cells.append((i,j,f0))
        assert not f0
    assert cells
    check=Counter()
    for i,j,c in cells:
        check[(i,j,1)]+=c
        check[(i+1,j,2)]+=c
        check[(i,j+1,1)]-=c
        check[(i,j,2)]-=c
    assert {k:n for k,n in check.items() if n}==flow
    origin=min(cells)
    sign=origin[2]
    xy=tuple(sorted((i-origin[0],j-origin[1],c*sign) for i,j,c in cells))
    assert xy in (((0,0,1),),((0,0,1),(2,0,1)),((0,0,1),(2,0,-1)))
    diffs[xy]+=1
assert tuple(sorted(diffs.values()))==(3,3,22)
for n in (4,8,16):
    path,_=meet(n)
    assert path is None
print("explicit commutator closed walk, universally simple in free metabelian lift; no dyadic below 32 there")
print("same-level differences: 22 single squares, 3 each signed two-square shape; nonzero winding L1 ≤ 4")
